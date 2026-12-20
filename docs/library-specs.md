# Library specifications

**Status:** the typed heap verifier does not read these files yet. Linking them to calls as extern contracts is a follow-up in [the coverage list](coverage.md#follow-ups). The loader and its tests are kept, so the specifications stay valid against the library signatures.

A library specification is a trusted description of a call into a package outside the checked module. A checker that uses it assumes the call returns normally, terminates and has no effects beyond those the specification states. The checker also assumes that libraries obey Go visibility and do not use `unsafe` or reflection on memory they were not given. Unexported fields and methods of local types remain untouched.

The specifications in [`internal/libspec/specs`](../internal/libspec/specs) are embedded in the CLI. Each import path has one file, such as `specs/go/types.goverify` for `go/types`. A declaration repeats the exact Go signature of the library function or method. The loader resolves it with `go/types` and rejects a mismatch, an unknown name or an unsupported clause. A method of a library interface describes every library implementation behind it. When a local interface call can reach a library method, that method's effects must be covered by the interface method: by none for a local interface.

Predeclared identifiers are specified in `specs/builtin.goverify`. It states that `Error` of the `error` interface has no effects. Every library implementation of `error` is assumed to meet this, so a call on a library error value relies on it. Local implementations of `Error` must meet the same specification.

A specification starts from the strongest effects: the call writes nothing, keeps nothing and calls nothing. Its clauses add the effects the library actually has, along with requirements and results.

```text
// specs/go/scanner.goverify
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
