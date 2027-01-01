# Contracts for imported Go code

A call into another package of the same Go module needs none of this: it uses [the contract there](goverify.md#contracts-across-packages). Use [workspace links](projects.md#verification-workspaces) to verify imported package functions against their implementations. An `extern func` contract describes code that lives elsewhere and is not checked. go-verify comes with contracts for common [library functions](library-specs.md), which apply to every package without a declaration. Write your own when a function has none or a proof needs a stronger fact. The verifier checks each declaration against the imported Go signature. The proof covers the caller for any implementation that satisfies the stated contract, including termination and the declared effects. The library implementation remains an assumption. **A successful proof using it is `CONDITIONAL` and exits 2.**

## A function from strings

[PrefixLength](../examples/external/prefix.go) returns the byte length of a matching prefix and zero on a mismatch. The proof needs just one fact about `strings.HasPrefix`, which the [shipped contract](../library/strings.goverify) states. The [contract file](../examples/external/prefix.goverify) covers the caller alone.

```text
// library/strings.goverify
package strings

extern func HasPrefix(s, prefix string) bool {
    ensures result implies len(prefix) <= len(s)
}
```

```text
// examples/external/prefix.goverify
package external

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

The native test executes the real Go implementation. The search found the [proof](../examples/external/proofs/PrefixLength.antt). In the true branch the assumed implication gives the upper bound. In the false branch zero is a valid length. The report names `Assumes external strings.HasPrefix (library/strings.goverify)`. The file is missing from the line when the assumption comes from your own contract.

To replace the shipped contract, declare the function in the caller's file.

```text
package external

import str "strings"

extern func str.HasPrefix(text, prefix string) bool {
    ensures result implies len(prefix) <= len(text)
}
```

Removing the implication leaves the upper bound unproved. Adding `requires len(text) > 0` would require the caller to establish it even on a mismatch.

## Binding and scope

- A call uses a [linked proof](projects.md#verification-workspaces) if there is one, then an `extern func` in the caller's file, then the contract in [another package of the module](goverify.md#contracts-across-packages), then the shipped contract. A call without any of them blocks translation.
- Put each `import "path"` or `import alias "path"` in the caller's `.goverify` file. The path of an `extern func` must be a direct import of the Go package. Imports, opaque declarations, definitions and external contracts have file scope. The alias may differ from the one in Go.
- Use `extern func pkg.Name(...)` for exported functions and `extern func (x *pkg.T) Name(...)` or `extern func (x pkg.T) Name(...)` for direct methods. Receiver, parameter and ordered result types must match Go exactly. Choose local parameter and result names in the external contract. Use ordinary [result names](goverify.md#result-names) for multiple outputs.
- Qualified types such as `token.Token` and `token.Position` follow the [ordinary type rules](values.md). Exported [constants](values.md#constants) such as `token.EOF` and `time.Second` can be used in Go and contracts. Constants that may differ between platforms, such as `runtime.GOOS`, are rejected.
- Use `requires`, `ensures` and `borrows` with the usual [permissions](goverify.md#permissions). State `ensures write(result)` if the caller may use a returned pointer or slice. A contract without permissions says that the function doesn't access memory reached from the arguments. An empty contract still assumes safe termination and compliance with the permission and frame rules. Only used declarations become proof dependencies.
- The contract also assumes what Go guarantees about any string result: its length fits in an `int`.
- [FirstPart](../examples/external/prefix.go) reads an element of a slice that `strings.Split` returns. The [shipped contract](../library/strings.goverify) allows this with `ensures write(result)`.
- The [call rules](goverify.md#helpers) apply to imported calls. A [variadic](goverify.md#variadic-functions) function is declared with `...T`. Generic operations, dynamic dispatch, promoted methods, implicit address-taking and `unsafe` are unsupported.

The Go front end resolves each declaration to a `go/types` function object in the loaded build. The generated manifest records the canonical path and symbol. The generated program uses the same call rule as local calls. The assumption is a premise of the theorem, not an axiom. Reviewing the contract includes checking that it is consistent, that the library really terminates for the admitted arguments and that its observations and effects match the model.

A local caller of `PrefixLength` must either discharge that dependency or explicitly allow `assumes PrefixLength`. With the latter, the report includes `Assumes PrefixLength via external strings.HasPrefix`. Without it, an unresolved dependency blocks the caller. Regenerate after editing a contract. The checker compares the current translation and manifest with the saved artifacts.

## Opaque state

When a Go type has implementation details outside the supported subset, declare what a contract can observe. The shipped [scanner contract](../library/go/scanner.goverify) models an initialized scanner with these declarations. The [token contract](../library/go/token.goverify) adds `opaque File {}`.

```text
package scanner

import "go/token"

opaque Scanner {
    Ready bool
    Remaining int
}

def ready(s *Scanner) bool {
    return s != nil && s.Ready && 0 <= s.Remaining
}

extern func (s *Scanner) Scan() (pos token.Pos, tok token.Token, lit string) {
    borrows write(s)
    requires ready(s)
    ensures ready(s)
    ensures tok != token.EOF implies s.Remaining < old(s.Remaining)
    ensures tok == token.EOF implies lit == ""
}
```

`Ready` and `Remaining` are logical observations. They need no corresponding Go fields. A [caller's contract](../scan.goverify) imports `go/scanner` and reads them as `sc.Ready` and `sc.Remaining`. Predicates stay local to their file. In your own file, qualify the type as in `opaque scanner.Scanner { Remaining int }`. It replaces the shipped model there, so also declare the operations that take the handle. An opaque declaration names an exported non-generic struct and lists zero or more basic-valued observations. The model also carries hidden state so two sources can have the same visible count and return different tokens. It preserves pointer identity and nil status across updates.

Use an opaque value as a direct pointer input or receiver with a written contract. In the Go body, test it against `nil` or pass the input directly to a contracted operation. The verifier rejects copying the pointer, accessing concrete fields through it, embedding it in a signature or returning it. Local helpers that take the handle need the same observations.

Reading an observation requires a positive share. A write call takes full permission, returns the updated state and gives back the borrowed permission. The abstraction assumes that handles don't interact inside the library. Include such interactions in the model before relying on a contract.

## The parser's scanner loop

[scanTokens](../scan.go) is the token-building part of [parseSpec](../parser.go). Run the saved [structured proof](../proofs/scanTokens.antt) with its local dependency.

```sh
./go-verify generate --func appendToken --spec functional .
./go-verify generate --func scanTokens .
./go-verify check --func scanTokens .
```

antt checks that the loop terminates, each append has permission and space, the returned cursor starts at zero and the nonempty token slice ends in `token.EOF` with empty text. These facts supply the data conditions used by [the cursor proofs](methods.md#advancing-the-parser). A subsequent call still has to establish the required receiver and slice borrows.

The caller supplies an initialized scanner, a non-nil file and the two borrows. The error handler must return normally. The remaining scan must take fewer than 16,777,216 non-EOF calls. The proof uses three shipped assumptions.

| Operation | Assumption used in the proof |
| --- | --- |
| `go/scanner.Scanner.Scan` | Each call terminates, preserves readiness and returns either EOF with empty text or a strictly smaller nonnegative count. Inserted semicolons count too. |
| `go/token.Token.String` | Rendering a token terminates safely. Its exact string is unconstrained. |
| `go/token.File.PositionFor` | Looking up a position on a non-nil file terminates safely under a read share. The file abstraction treats positions already scanned as stable while the scanner builds its line table. |

The loop maintains `integer(len(p.toks)) + sc.Remaining < 16777216`. Skipping an inserted semicolon decreases the count without extending the buffer. Keeping a non-EOF token increases the length by one and decreases the count by at least one. EOF consumes the reserved final slot and exits. A 64-byte `lexeme` makes this bound sufficient for the [1 GiB allocation limit](values.md#slice-construction-and-growth). Changing strict progress to `<=` leaves the termination proof open.

[`scanSpec`](../scan.go) uses the source length for both the token file and scanner input. It rejects files larger than 16,777,214 bytes. This leaves space for one inserted semicolon at EOF and the EOF token itself, assuming the scanner emits at most one other token per byte. The error callback records the first error, including errors detected by `Init`. After scanning, `scanSpec` reports that error before any parser action. The `scanTokens` theorem alone does not check initialization, the callback, the initial count bound or exact token and position fidelity.

Native property testing cannot synthesize opaque inputs. Differential testing needs translated bodies for all calls, so it reports imported contracts as unsupported. [Regression tests](../external_test.go) also run the real Go scanner on empty input, punctuation, comments, explicit and inserted semicolons and a malformed file.
