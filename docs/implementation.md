# How translation and proof checking work

The command has two inputs for each target, a Go declaration and a contract. Both reach the same typed program representation before any Lean is printed.

| Stage | Responsibility | Main files |
| --- | --- | --- |
| Go frontend | Parse the package with `go/parser`, type-check it with `go/types` and 32-bit sizes, and resolve each `go/ast` identifier using its `types.Object` | [source.go](../source.go), [translate.go](../translate.go) |
| Contract frontend | Tokenize with `go/scanner`, parse declarations and expressions with precedence, then resolve names and types in lexical scopes | [parser.go](../parser.go), [contract.go](../contract.go) |
| Loop matching | Match structured selectors to Go statement nodes and reject ambiguous or missing bindings | [loops.go](../loops.go) |
| Typed program | Represent words, mathematical integers, formulas and commands with distinct Go node families | [internal/ir](../internal/ir/ast.go) |
| Lean output | Render those nodes as constructor applications, keeping layout separate from meaning | [internal/lean](../internal/lean/print.go), [generate.go](../generate.go) |
| Proof checking | Compile the library, program, proof and audit with Lean. Track helper premises and their verdicts | [check.go](../check.go), [GoVerify.lean](../lean/GoVerify.lean), [Audit.lean](../lean/Audit.lean) |

## Follow one read

In `return xs[0]`, Go resolves `xs` to the input slice object. The translator constructs an `ir.Return` containing an `ir.Read` whose index is `ir.Lit(0)`. A shadowing variable with the same spelling has a different object. Contract indexing constructs the same kind of read after checking the base and index types.

The printer serializes the command as `(.ret (.read (.lit 0)))`. It only emits fixed constructor names, numeric literals, booleans and module scaffolding. No Go or contract identifiers are interpolated as Lean code. Source positions for diagnostics come from the current input. The manifest keeps track of contract selection and helper assumptions separately.

During `check`, Lean parses the module, elaborates `program : GV.Program` and checks its types. The Go representation models the verifier's domain-specific syntax. Lean itself handles general Lean syntax, including the handwritten proof. The Lean function `vc` derives bounds and read-permission obligations. The theorem `sound` links these obligations to finite execution under `Finishes`. The user proves `TotalCorrect program`.

## Keep proofs stable

A proof imports `Generated`. Each target gets its own generated directory and a fresh compilation directory, so the import and theorem names can stay fixed. Only the compiled library is shared between checks of a caller and its helpers. The checker recomputes the outputs and rejects stale or edited inputs. It never uses an existing project `.olean` as proof evidence.

Go locals and quantified binders get fresh slots per translation. The numbers are implementation details. Use hypotheses to infer the relevant values in a proof. For example, the indexed [Min proof](../examples/indexed/proofs/Min.lean) uses the loop invariant and guard.

```lean
obtain ⟨idx, inc, next, bounds⟩ := index_step fits lower guard
```

This obtains the read bound and facts about the increment even when a new local shifts the index to another slot. A different guard or measure can require a different proof. The checker always rechecks the theorem.

## Extending the language

1. Decide the Go and contract typing rules. Cover name resolution and failure cases in [structural tests](../ast_test.go).
2. If the operation is new to the model, add its typed node and the corresponding Lean constructor. Define its behavior, safety conditions and any required verification rule. Update the soundness proof.
3. Add the constructor mapping in the printer. Test an executable example with Lean and a mutation that must fail. Include an [edit-and-regenerate test](../regeneration_test.go) when changing a proof interface.
4. Update the [language reference](goverify.md) and run the [full suite](../README.md#test).

The translator and its faithful correspondence to Go remain trusted. Typed nodes catch category mistakes, such as a formula used as an index. They cannot detect a dropped branch or reversed comparison. See the [trust reduction plan](../specs/soundness-and-scope.md#trust-model).
