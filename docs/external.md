# Contracts for imported Go code

Use [workspace links](projects.md#verification-workspaces) to verify imported package functions against their implementations. Use `extern func` when a proof needs a fact about a library call. The verifier checks the declaration against the imported Go signature. Lean checks the caller for any implementation that satisfies the stated contract, including termination and the declared effects. The library implementation remains an assumption. **A successful proof using it is `CONDITIONAL` and exits 2.**

## A function from strings

[PrefixLength](../examples/external/prefix.go) returns the byte length of a matching prefix and zero on a mismatch. Its [contract](../examples/external/prefix.goverify) needs just one fact about `strings.HasPrefix`.

```text
package external

import str "strings"

extern func str.HasPrefix(text, prefix string) bool {
    ensures result implies len(prefix) <= len(text)
}

func PrefixLength(text, prefix string) int {
    ensures 0 <= result && result <= len(text)
    ensures result == 0 || result == len(prefix)
}
```

Run these commands from the repository root.

```sh
go build -o go-verify .
./go-verify test --func PrefixLength --cases 100 examples/external
./go-verify generate examples/external
./go-verify check examples/external
```

The native test executes the real Go implementation. The [Lean proof](../examples/external/proofs/PrefixLength.lean) uses `go_mem_quick program`. In the true branch the assumed implication gives the upper bound. In the false branch zero is a valid length. The report names `Assumes external strings.HasPrefix`. Removing the implication leaves the upper bound unproved. Adding `requires len(text) > 0` to the external contract would require the caller to establish it even on a mismatch.

## Binding and scope

- Put each `import "path"` or `import alias "path"` in the caller's `.goverify` file. Each path must be a direct import of the Go package. Imports, opaque declarations, predicates and external contracts have file scope. The alias may differ from the one in Go.
- Use `extern func pkg.Name(...)` for exported functions and `extern func (x *pkg.T) Name(...)` or `extern func (x pkg.T) Name(...)` for direct methods. Receiver, parameter and ordered result types must match Go exactly. Choose local parameter and result names in the external contract. Use ordinary [result names](goverify.md#result-names) for multiple outputs.
- Qualified types such as `token.Token` and `token.Position` follow the [ordinary type rules](values.md). A directly selected exported constant such as `token.EOF` can be used in Go and contracts when its named integer type belongs to the same explicitly imported package. Its value comes from the selected build. General imported constant expressions and platform-dependent untyped constants remain unsupported.
- Use `requires`, `ensures` and `borrows`. Omitting all borrows requests read shares. Any mutation requires an explicit write borrow. An empty contract still assumes safe termination and compliance with the permission and frame rules. Only used declarations become proof dependencies.
- The [call rules](goverify.md#helpers) apply to imported calls. Generic and variadic operations, dynamic dispatch, promoted methods, implicit address-taking and `unsafe` are unsupported. A missing declaration blocks translation. Library proofs in another package are never linked automatically, even in a project run.

The Go front end resolves each declaration to a `go/types` function object in the loaded build. The generated manifest records the canonical path and symbol. The generated Lean module uses the same `GV.Meets` premise and `GV.Cmd.call` rule as local calls. No extra Lean axiom is introduced. Reviewing the contract includes checking that it is consistent, that the library really terminates for the admitted arguments and that its observations and effects match the model.

A local caller of `PrefixLength` must either discharge that dependency or explicitly allow `assumes PrefixLength`. With the latter, the report includes `Assumes PrefixLength via external strings.HasPrefix`. Without it, an unresolved dependency blocks the caller. Regenerate after editing a contract. The checker compares the current translation and manifest with the saved artifacts.

## Opaque state

When a Go type has implementation details outside the supported subset, declare what a contract can observe. The [scanner contract](../scan.goverify) models an initialized scanner and a file with these declarations.

```text
import "go/scanner"
import "go/token"

opaque scanner.Scanner {
    Ready bool
    Remaining int
}
opaque token.File {}

pred ready(sc *scanner.Scanner) {
    return sc != nil && sc.Ready && 0 <= sc.Remaining
}

extern func (sc *scanner.Scanner) Scan() (pos token.Pos, kind token.Token, text string) {
    borrows write(sc)
    requires ready(sc)
    ensures ready(sc)
    ensures kind != token.EOF implies sc.Remaining < old(sc.Remaining)
    ensures kind == token.EOF implies text == ""
}
```

`Ready` and `Remaining` are logical observations. They need no corresponding Go fields. An opaque declaration names an exported non-generic struct and lists zero or more basic-valued observations. The model also carries hidden state so two sources can have the same visible count and return different tokens. It preserves pointer identity and nil status across updates.

Use an opaque value as a direct pointer input or receiver with a written contract. In the Go body, test it against `nil` or pass the input directly to a contracted operation. The verifier rejects copying the pointer, accessing concrete fields through it, embedding it in a signature or returning it. Local helpers that take the handle need matching observations in their own file.

Reading an observation requires a positive share. A write call takes full permission, returns the updated state and gives back the borrowed permission. One writable opaque handle can coexist with read-only handles when every shared parameter is opaque and each has a different Go type. The abstraction assumes the observable states are independent. Distinct handle types alone cannot rule out hidden interactions inside a library. Include those interactions in the model before relying on such a contract.

## The parser's scanner loop

[scanTokens](../scan.go) is the token-building part of [parseSpec](../parser.go). Run the saved [structured proof](../proofs/scanTokens.lean) with its local dependency.

```sh
./go-verify generate --func appendToken --spec functional .
./go-verify generate --func scanTokens .
./go-verify check --func scanTokens .
```

Lean checks that the loop terminates, each append has permission and space, the returned cursor starts at zero and the nonempty token slice ends in `token.EOF` with empty text. These facts supply the data conditions used by [the cursor proofs](methods.md#advancing-the-parser). A subsequent call still has to establish the required receiver and slice borrows.

The caller supplies an initialized scanner, a non-nil file and the two borrows. The error handler must return normally. The remaining scan must take fewer than 16,777,216 non-EOF calls. The proof uses three external assumptions.

| Operation | Assumption used in the proof |
| --- | --- |
| `go/scanner.Scanner.Scan` | Each call terminates, preserves readiness and returns either EOF with empty text or a strictly smaller nonnegative count. Inserted semicolons count too. |
| `go/token.Token.String` | Rendering a token terminates safely. Its exact string is unconstrained. |
| `go/token.File.PositionFor` | Looking up a position on a non-nil file terminates safely under a read share. The file abstraction treats positions already scanned as stable while the scanner builds its line table. |

The loop maintains `mathInt(len(p.toks)) + mathInt(sc.Remaining) < 16777216`. Skipping an inserted semicolon decreases the count without extending the buffer. Keeping a non-EOF token increases the length by one and decreases the count by at least one. EOF consumes the reserved final slot and exits. A 64-byte `lexeme` makes this bound sufficient for the [1 GiB allocation limit](values.md#slice-construction-and-growth). Changing strict progress to `<=` leaves the termination proof open.

[`scanSpec`](../scan.go) uses the source length for both the token file and scanner input. It rejects files larger than 16,777,214 bytes. This leaves space for one inserted semicolon at EOF and the EOF token itself, assuming the scanner emits at most one other token per byte. The error callback records the first error, including errors detected by `Init`. After scanning, `scanSpec` reports that error before any parser action. The `scanTokens` theorem alone does not check initialization, the callback, the initial count bound or exact token and position fidelity.

Native property testing cannot synthesize opaque inputs. Differential testing needs executable Lean bodies for all calls, so it reports imported contracts as unsupported. [Regression tests](../external_test.go) also run the real Go scanner on empty input, punctuation, comments, explicit and inserted semicolons and a malformed file.
