# Methods and nested state

Use the Go receiver in the contract. Select a method with `--func T.Method` for both `T` and `*T`. The receiver name, type and pointer marker must match the Go declaration. For example, the verifier has this method in [parser.go](../parser.go).

```go
func (p *parser) cur() lexeme { return p.toks[p.at] }
```

Its [contract](../parser.goverify) separates two resources.

```text
func (p *parser) cur() lexeme spec functional {
    borrows read(p)
    borrows read(p.toks)
    requires p != nil
    requires 0 <= p.at && p.at < len(p.toks)
    unreachable fail
    ensures result == p.toks[p.at]
}
```

The first borrow supplies access to the cursor and the slice header. The second supplies access to the visible elements of the backing array. Each needs a positive share. Lean checks the nil guard, index bounds, both accesses, termination, the exact returned token and preservation of the shares. A caller must establish these conditions. This proof alone says nothing about whether the parser constructs a valid token stream.

From the repository root, try the [saved proof](../proofs/parser.cur@functional.lean) and compare the actual Go method with the Lean model on one input.

```sh
go build -o go-verify .
./go-verify generate --func parser.cur --spec functional .
./go-verify check --func parser.cur --spec functional .
./go-verify test --func parser.cur --spec functional --case '{"p":{"at":0,"toks":[{"text":"sample"}]}}' .
```

In a [replay](testing.md), provide the receiver under its Go name, here `p`. Generation refreshes `.goverify/parser.cur@functional/` and preserves edits in `proofs/parser.cur@functional.lean`.

## Advancing the parser

[`pop` and `eat`](../parser.go) both change `p.at`. Their [contracts](../parser.goverify) borrow `write(p)` for the cursor and `read(p.toks)` for the elements. They share this definition at entry and return.

```text
def validCursor(p *parser) bool {
    return p != nil && 0 <= p.at && p.at < len(p.toks) &&
           p.toks[len(p.toks) - 1].text == ""
}
```

The bounds imply the slice is nonempty before the final access. The last visible token has empty text, the parser's EOF sentinel. The definition does not require the other tokens to have nonempty text.

| Operation | Additional precondition | Result | Final cursor |
| --- | --- | --- | --- |
| [`pop()`](../proofs/parser.pop@functional.lean) | The current text is nonempty | The complete entry token | `old(p.at) + 1` |
| [`eat(s)`](../proofs/parser.eat@functional.lean) on a match | `s != ""` | `true` | `old(p.at) + 1` |
| `eat(s)` on a mismatch, including at EOF | `s != ""` | `false` | `old(p.at)` |

The tokens are only borrowed for reading. The generated view checks preserve the backing identity, offset, length, capacity and nil status of `p.toks`. The contracts don't say that the token contents stay the same, because the model can't yet rule out that they overlap the parser object. [Separating permissions](../specs/contract-language.md#permissions) will.

For `pop`, the postcondition of `cur` identifies the exact token. Its nonempty text rules out the [marked call to `fail`](goverify.md#unreachable-calls) and proves that the index differs from `len(p.toks)-1`. Hence the next index is strictly below the slice length and the signed 64-bit increment cannot wrap. For `eat`, the comparison `p.cur().text != s` returns early on a mismatch. On a match, `s != ""` gives the precondition of `pop`. The caller uses the receiver state returned by that call.

```sh
./go-verify generate .
./go-verify check --func parser.eat --spec functional .
./go-verify test --func parser.eat --spec functional --case '{"p":{"at":0,"toks":[{"text":"x"},{}]},"s":"x"}' .
./go-verify test --func parser.eat --spec functional --case '{"p":{"at":1,"toks":[{"text":"x"},{}]},"s":"x"}' .
```

`parseSpec` calls [`appendToken`](../parser.go) before breaking on `token.EOF`. The [append proof](../proofs/appendToken@functional.lean) covers a single step under a size bound for reallocation and a [capacity borrow](values.md#slice-construction-and-growth). It preserves the prefix and shows that appending a token with empty text establishes the last-element condition. Proving that the scanner supplies this token and that the loop terminates remains open, as does verification of intentional diagnostics. Calling `pop` at EOF or asking `eat` to consume the empty string is outside the verified domain.

## Choosing a helper theorem

The [safety contract for pop](../proofs/parser.pop@safety.lean) admits a token stream without an EOF sentinel if the current token has nonempty text and there is room to advance. The functional contract uses `validCursor` and guarantees the exact result, next position and unchanged tokens. A caller must establish the entry conditions of the chosen theorem.

The two `eat` contracts both use `parser.cur.functional` to identify the current token. The [safety proof](../proofs/parser.eat@safety.lean) calls `parser.pop.safety`. The [functional proof](../proofs/parser.eat@functional.lean) calls `parser.pop.functional` to establish cursor advancement and token preservation.

Both contracts for `want` use `parser.eat.functional`. They require a nonempty expected string matching the current token. That guarantee makes the diagnostic in `if !p.eat(s)` unreachable. The [functional proof](../proofs/parser.want@functional.lean) also establishes that the cursor advances by one. Handling a mismatch remains outside these contracts.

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

- Use direct local calls or [imported methods with an explicit contract](external.md). [Read-only calls](goverify.md#helpers) can also appear in larger expressions. Write `assumes Cursor.Current` to allow a [conditional proof](goverify.md#helpers). Method values, promoted methods, interface dispatch and generic receivers are unsupported. Calling a pointer method on a local variable takes [its address](values.md#pointers). A method expression can be called directly, as in `(*T).M(&x)`, and is unsupported elsewhere.
- A borrow path starts at a parameter or receiver and follows explicit struct fields. Its target must be a slice, map or pointer to a struct. A value receiver needs no borrow for its own fields stored by value.
- Several [pointers](values.md#pointers) can be writable, but only one slice or map. Assign to its value fields, including fields of nested value structs. Changes through nested references, replacement of shared fields, and recursive types are unsupported. Slice and map elements must be free of shared references.
