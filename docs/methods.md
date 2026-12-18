# Methods and nested state

Use the Go receiver in the contract. Select a method with `--func T.Method` for both `T` and `*T`. The receiver name, type and pointer marker must match the Go declaration. For example, the verifier has this method in [parser.go](../parser.go).

```go
func (p *parser) cur() lexeme { return p.toks[p.at] }
```

Its [contract](../parser.goverify) separates two resources.

```text
func (p *parser) cur() lexeme {
    borrows read(p)
    borrows read(p.toks)
    requires p != nil
    requires 0 <= p.at && p.at < len(p.toks)
    ensures result == p.toks[p.at]
}
```

The first borrow supplies access to the cursor and the slice header. The second supplies access to the visible elements of the backing array. Each needs a positive share. Lean checks the nil guard, index bounds, both accesses, termination, the exact returned token and preservation of the shares. A caller must establish these conditions. This proof alone says nothing about whether the parser constructs a valid token stream.

From the repository root, try the [saved proof](../proofs/parser.cur.lean) and compare the actual Go method with the Lean model on one input.

```sh
go build -o go-verify .
./go-verify generate --func parser.cur .
./go-verify check --func parser.cur .
./go-verify test --func parser.cur --differential --case '{"p":{"at":0,"toks":[{"text":"sample"}]}}' .
```

In a [replay](testing.md), provide the receiver under its Go name, here `p`. Generation refreshes `.goverify/parser.cur/` and preserves edits in `proofs/parser.cur.lean`.

## Updating the receiver

In [the cursor example](../examples/methods/example.go), a pointer method calls a value method and updates one field of a nested struct.

```go
type Position struct{ At int }
type Cursor struct {
    Tokens []int
    Pos    Position
}

func (c Cursor) Current() int { return c.Tokens[c.Pos.At] }

func (c *Cursor) Take() int {
    v := c.Current()
    c.Pos.At++
    return v
}
```

```text
func (c Cursor) Current() int {
    borrows read(c.Tokens)
    requires 0 <= c.Pos.At && c.Pos.At < len(c.Tokens)
    ensures result == c.Tokens[c.Pos.At]
}

func (c *Cursor) Take() int {
    borrows write(c)
    borrows read(c.Tokens)
    requires c != nil
    requires 0 <= c.Pos.At && c.Pos.At < len(c.Tokens)
    ensures result == old(c.Tokens[c.Pos.At])
    ensures c.Pos.At == old(c.Pos.At) + 1
}
```

`Current` receives a copy of the struct. Its slice still refers to shared storage. `Take` needs full permission for the pointed-to struct to change `Pos.At`. It must establish that copying the receiver is safe and that `Current` can read the selected element. The last call on a nonempty cursor may advance to exactly `len(c.Tokens)`. Another call requires a fresh proof that the cursor is in bounds.

Generate both sides of the call before checking the [proofs](../examples/methods/proofs).

```sh
./go-verify generate examples/methods
./go-verify check examples/methods
./go-verify test --func Cursor.Take --case '{"c":{"Tokens":[3,5],"Pos":{"At":1}}}' examples/methods
```

[Cursor.Count](../examples/methods/proofs/Cursor.Count.lean) ranges over `c.Tokens`. The invariant `0 <= n && n <= completed` proves that the count stays within the slice length and the increment cannot overflow. The range rule proves termination.

[Table.Current and Bookmark.Current](../examples/methods/example.goverify) use the same method name on other types. They show how to read a nested map and guard a nullable pointer. A borrow of a nested resource is conditional on its containing pointers being present. It supplies no permission to dereference those pointers.

## Limits

- Use direct same-package calls in assignments, call statements and returns. Write `assumes Cursor.Current` to allow a [conditional proof](goverify.md#helpers). Method values, method expressions, promoted methods, interface dispatch, generic receivers and implicit address-taking are unsupported.
- A borrow path starts at a parameter or receiver and follows explicit struct fields. Its target must be a slice, map or pointer to a struct. A value receiver needs no borrow for its own fields stored by value.
- One shared input can be writable. Assign to its value fields, including fields of nested value structs. Changes through nested references, replacement of shared fields, recursive types and general aliases are unsupported. Slice and map elements must be free of shared references.
