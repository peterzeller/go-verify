# Library specifications

go-verify comes with contracts for functions of the Go standard library. They are written in the [ordinary contract language](goverify.md) as `extern func` declarations: the code lives elsewhere, and the contract is trusted. Every package can use them without a declaration, and each use makes the result `CONDITIONAL`.

The files under [`library`](../library) are embedded in the CLI. Each import path has one file, such as `library/go/scanner.goverify` for `go/scanner`. A file describes its own package, so its functions and types need no qualifier. It can hold imports, `opaque` types, definitions and `extern func` declarations.

| Package | Functions |
| --- | --- |
| [`strings`](../library/strings.goverify) | `Cut`, `CutPrefix`, `CutSuffix`, `Fields`, `HasPrefix`, `HasSuffix`, `Join`, `Repeat`, `ReplaceAll`, `Split`, `ToLower`, `TrimPrefix`, `TrimSpace`, `TrimSuffix` |
| [`strconv`](../library/strconv.goverify) | `Atoi`, `FormatBool`, `FormatFloat`, `FormatInt`, `FormatUint`, `Itoa`, `ParseFloat`, `ParseInt`, `Quote`, `Unquote` |
| [`path/filepath`](../library/path/filepath.goverify) | `Abs`, `Base`, `Clean`, `Dir`, `FromSlash`, `IsAbs`, `Rel`, `ToSlash` |
| [`os`](../library/os.goverify) | `Environ`, `Getenv`, `Getwd`, `MkdirAll`, `MkdirTemp`, `ReadFile`, `RemoveAll`, `UserCacheDir`, `WriteFile` |
| [`go/scanner`](../library/go/scanner.goverify) | `Scanner.Scan`, `Error.Error` |
| [`go/token`](../library/go/token.goverify) | `File.Base`, `File.PositionFor`, `IsExported`, `Pos.IsValid`, `Position.String`, `Token.Precedence`, `Token.String` |

An empty contract states that the call terminates, does not panic and leaves the caller's memory unchanged. The model has no file system or environment, so it says nothing about effects there. A caller cannot conclude that two equal calls return the same result.

Declare the function in the caller's file to [replace a shipped contract](external.md#a-function-from-strings).

## Adding a contract

1. Look for reasons the function can panic and state them as `requires`. `strconv.FormatInt` needs a base from 2 to 36.
2. Add `borrows read(p)` for memory the function reads and `borrows write(p)` for memory it changes. Add `ensures write(result)` for a pointer or slice result that is new, so the caller may use it. Leave out functions that never return, call back into the program or keep an argument.
3. Add only the results that a proof needs.
4. Remove the function from the older files below and run `go test -run Shipped .`. The test resolves every declaration against the Go signature.

These contracts are trusted, not proved. The review of a change to them is the review of the extra trust.

## Older specifications

The files under [`internal/libspec/specs`](../internal/libspec/specs) use an earlier `unchecked func` notation that no checker reads. They remain as notes for functions the contract language cannot describe yet, such as variadic functions, callbacks and interface results. Convert a declaration to `extern func` when a proof needs it. No function is described in both places. The rest of this page documents that notation.

A specification repeats the exact Go signature. The loader resolves it with `go/types` and rejects a mismatch, an unknown name or an unsupported clause. A method of a library interface describes every library implementation behind it.

Predeclared identifiers are specified in `specs/builtin.goverify`. It states that `Error` of the `error` interface has no effects. Every library implementation of `error` is assumed to meet this, so a call on a library error value relies on it. Local implementations of `Error` must meet the same specification.

A specification starts from the strongest effects: the call writes nothing, keeps nothing and calls nothing. Its clauses add the effects the library actually has, along with requirements and results.

```text
package scanner

import "go/token"

unchecked func (s *Scanner) Init(file *token.File, src []byte, err ErrorHandler, mode Mode) {
    requires s != nil && file != nil && file.size == len(src)
    ensures initialized(s)
    nilable err
    calls err
    retains err
    writes s
}

unchecked func (s *Scanner) Scan() (pos token.Pos, tok token.Token, lit string) {
    requires initialized(s)
    progress tok != token.EOF
    writes s
    calls any
}

unchecked func NewIdent(name string) *Ident {   // in specs/go/ast.goverify
    ensures result != nil
}
```

| Clause | Meaning |
| --- | --- |
| `requires c` | Lean checks the condition at every call. Conditions compare arguments, lengths and fields, or state `initialized(x)`. |
| `ensures c` | The translator adds the fact after the call. `ensures a implies b` adds `b` when `a` holds. Predicates include `initialized`, `comparable`, `iterator`, `reflects(result, x)` and `invokes(result, f)`. |
| `calls f, Method` | The call may invoke the named function parameters, exported methods of reachable values, or reflected handles. |
| `calls any` | The call may invoke every function argument, every exported method and function reachable from its arguments, and the callbacks its package retained earlier. |
| `recovers Method` | Panics of the named callbacks are recovered by the library. |
| `retains p, q` | The call may keep the named arguments, so later calls into the package or its importers can use them. |
| `writes p, q` | The call may write memory that the named arguments reach. |
| `nilable f` | A nil function argument is allowed. |
| `async f`, `concurrent` | The call may run `f` later on another goroutine, or the call itself is safe to make concurrently. |
| `progress c` | A loop whose exit depends on this call terminates while `c` holds at each iteration. The library must eventually make `c` false. |

A type declaration such as `unchecked type File struct { invariant forall d in Decls { d != nil } }` states a field invariant of library-built values. An interface can be declared `comparable` or `populated` when every dynamic value has a comparable or non-nil concrete type.

These specifications are trusted, not proved. The review of a change to these files is the review of the extra trust. Keep each specification as weak as the program allows. A file whose declarations do not match the loaded package is rejected.

## Trusted local functions

The model has no reflection. **A local function that calls into `reflect` is not verified.** It needs an unchecked specification, written in the same form as a library specification under the import path of its package, for example `specs/github.com/peterzeller/go-verify/internal/property/worker.goverify`. The body of such a function, and the closures inside it, are then trusted. Callers rely on the specification, and Lean checks its `requires` at each call.

A trusted body belongs to its package, so it may write and call unexported fields and methods of the types that package declares. `writes p` and `calls Method` cover those as well. Keep this core small. Give each trusted function a narrow signature, keep its body short, do the checks that need no reflection in a verified caller, and prefer rewriting without reflection. `guard` formats type names with `%T` of an empty array instead of `reflect.TypeFor`. The property worker keeps its reflective decoding and calls in about twenty small helpers, while the request handling around them is verified.

The trusted specifications are embedded in the CLI together with the library specifications. A project cannot yet supply its own, so this mechanism currently serves go-verify itself.
