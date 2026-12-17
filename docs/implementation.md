# How translation and proof checking work

The command has two inputs for each target, a Go declaration and a contract. The signature and operations select one of two typed representations. Both keep program and contract expressions as trees until Lean source is printed.

| Stage | Responsibility | Main files |
| --- | --- | --- |
| Go frontend | Parse the package with `go/parser`, type-check it with `go/types` and 32-bit sizes, and resolve each `go/ast` identifier using its `types.Object` | [source.go](../source.go), [translate.go](../translate.go) |
| Contract frontend | Tokenize with `go/scanner`, parse declarations and expressions with precedence, then resolve names and types in lexical scopes | [parser.go](../parser.go), [contract.go](../contract.go) |
| Typed data | Check supported types, translate typed statements and check contract expressions using Go type rules | [value_types.go](../value_types.go), [value_translate.go](../value_translate.go), [value_contract.go](../value_contract.go) |
| Loop matching | Match structured selectors to Go statement nodes and reject ambiguous or missing bindings | [loops.go](../loops.go) |
| Typed program | Represent words, mathematical integers, formulas and commands with distinct Go node families | [integer and loop nodes](../internal/ir/ast.go), [typed values](../internal/ir/values.go) |
| Lean output | Render those nodes as constructor applications, keeping layout separate from meaning | [loop printer](../internal/lean/print.go), [value printer](../internal/lean/values.go), [generate.go](../generate.go) |
| Proof checking | Compile the library, program, proof and audit with Lean. Track helper premises and their verdicts | [check.go](../check.go), [GoVerify.lean](../lean/GoVerify.lean), [Values.lean](../lean/Values.lean), [Audit.lean](../lean/Audit.lean) |

## Follow one read in the integer fragment

In `return xs[0]`, Go resolves `xs` to the input slice object. The translator constructs an `ir.Return` containing an `ir.Read` whose index is `ir.Lit(0)`. A shadowing variable with the same spelling has a different object. Contract indexing constructs the same kind of read after checking the base and index types.

The printer serializes the command as `(.ret (.read (.lit 0)))`. It only emits fixed constructor names, numeric literals, booleans and module scaffolding. No Go or contract identifiers are interpolated as Lean code. Source positions for diagnostics come from the current input. The manifest keeps track of contract selection and helper assumptions separately.

During `check`, Lean parses the module, elaborates `program : GV.Program` and checks its types. The Go representation models the verifier's domain-specific syntax. Lean itself handles general Lean syntax, including the handwritten proof. The Lean function `vc` derives bounds and read-permission obligations. The theorem `sound` links these obligations to finite execution under `Finishes`. The user proves `TotalCorrect program`.

## Follow one write in the typed data fragment

Consider [Move](../examples/values/example.go). Its Go signature has a pointer to a struct, a signed 32-bit delta and no result. The contract binds names and structural type references to the Go signature. The contract translator builds Go expression nodes in separate entry and return scopes. A synthetic declaration lets `go/types` apply the same 32-bit sizes as the source loader, including when checking literals. In a write postcondition, `old` resolves the writable parameter to its entry binding. The post-state binding reads the updated object. Go resolves fields and conversions in both expressions.

The assignment `p.X = p.X + delta` becomes a typed `ir.StoreUpdate`. The selection path comes from `types.Selection`. The replacement record contains the new X and the previous Y. The printer represents the struct as a product in declaration order. It emits a typed `GV.Data.Program` with an entry borrow, a precondition, a body and a postcondition. A write carries the updated snapshot alongside the ordinary result, which is `Unit` here. Other parameters still reference the input tuple.

- `Exec α` is Lean syntax for a computation returning an `α`. Its constructors are pure values, guarded values, bindings and branches. A binding includes a Lean function from the value to the rest of the tree. Each local assignment gets a fresh binding. Even a discarded operand must pass its guards. Short-circuit operations only require the taken branch.
- `World` contains an immutable permission ledger and the caller's shares. `deref` guards the pointer read. `setRef` guards the write and preserves the allocation identity. Slice and map updates use `setSlice` and `setMap`. The translator excludes additional writable aliases. All reads and writes in a proof use the same permission world.
- `Returns` records a finite evaluation. `wp` derives sufficient conditions for that evaluation and its postcondition. The proved theorem `GV.Data.sound` connects the two. The tactic `verify_values program` applies `GV.Data.verify` and simplifies the resulting goals. This finite language has no loops or recursive calls.
- The model quantifies over snapshots. For example, maps use lists with first-match lookup and replacement of all entries for a key. This includes every finite map with distinct keys, plus lists with duplicate keys. Independent read-only snapshots need not agree on aliases. These extra states can make proofs harder. Writes have only one shared root.

Both printers emit a `requiredClaim` definition for the corresponding total correctness theorem. A separate Lean module requires `verified` at that type and inspects its transitive axioms. The checker rebuilds the model, including `Values.lean` for the data fragment, from embedded sources.

## Keep proofs stable

A proof imports `Generated`. Each target gets its own generated directory and a fresh compilation directory, so the import and theorem names can stay fixed. Only the compiled library is shared between checks of a caller and its helpers. The checker recomputes the outputs and rejects stale or edited inputs. It never uses an existing project `.olean` as proof evidence.

In the integer fragment Go locals and quantified binders get fresh slots per translation. The numbers are implementation details. Use hypotheses to infer the relevant values in a proof. For example, the indexed [Min proof](../examples/indexed/proofs/Min.lean) uses the loop invariant and guard.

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
