# Verify UUID formatting across Go packages

The [UUID case study](../uuid_test.go) checks the original
[`github.com/pborman/uuid` v1.2.1](https://github.com/pborman/uuid/tree/v1.2.1)
against Go 1.24.4's `encoding/hex`. It selects three functions out of 45
declarations in the active UUID package. The proofs cover formatting and
runtime safety from function entry. They make no claim about UUID generation,
parsing, package initialization or the remaining declarations.

## What is proved

The [format predicate](../testdata/uuid/format.goverify) defines the 36-byte
lowercase representation. The example input with bytes `00 11 22 … ee ff`
produces `00112233-4455-6677-8899-aabbccddeeff`. The quantifier checks both
digits of every byte. Four explicit tests cover the hyphens.

| Function | Contract |
| --- | --- |
| [encodeHex](../testdata/uuid/uuid.goverify) | Given 16 readable input bytes and a writable destination of length at least 36, the first 36 slots must be disjoint from the input. The output has the specified format and every later destination byte is unchanged. |
| [UUID.MarshalText](../testdata/uuid/marshal.goverify) | Returns the formatted bytes with length and capacity 36 for a 16-byte input. Other lengths return a nil slice. The error is always nil. |
| [UUID.String](../testdata/uuid/uuid.goverify) | Returns the formatted string for a 16-byte input and the empty string for every other length. |

Both methods require only a read borrow of the receiver. The
[shared allocation proof](../testdata/uuid/Buffer.lean) establishes that
the local array is fresh, held in full after the call and disjoint from the
receiver. The [MarshalText proof](../testdata/uuid/MarshalText.lean)
returns its slice. The [String proof](../testdata/uuid/String.lean)
copies its bytes into an immutable string.

[encodeHex](../testdata/uuid/EncodeHex.lean) composes five calls with four
single-byte writes. Each call uses the generated
[Encode contract](../testdata/hex/hex.goverify) for its destination view.
The first and last views extend to the end of the destination. Preserving
the extra bytes depends on Encode's suffix guarantee. The checker separately
checks the [existing Encode proof](../testdata/hex/HexEncode.lean) against
the imported implementation and audits all four proofs. There is no assumed
external contract or error sentinel on this path. As for local calls, Go
translation, contract translation, helper linking and model fidelity are
trusted. See [the trust boundary](../README.md#scope-and-trust).

## Reproduce the check

From the repository root with Go 1.24.4 and Lean 4.24.0 on PATH, run

```sh
go test -count=1 -timeout 15m -v -run '^TestUUID' .
```

The test dependency is pinned by `go.mod` and `go.sum`. The test assembles
the shared format definitions with each file's contracts, prepares the
existing hex proof from the same modules as the hex test, and runs the
ordinary CLI code on the original package. The native tests execute the
pinned Go code. Only run them on trusted packages.

To keep the verification files for editing, use a fresh workspace. The
short test creates it and generates the models without running Lean.
It refuses to overwrite an existing workspace.

```sh
go build -o go-verify .
work="$(mktemp -d)/verification"
GOVERIFY_UUID_WORKSPACE="$work" go test -short -count=1 -run '^TestUUIDProof$' .
pkg="$(go list -m -f '{{.Dir}}' github.com/pborman/uuid)"
./go-verify check --workspace "$work" --link encoding/hex "$pkg"
```

Expect three `VERIFIED` results and exit status 0. For a focused edit,
modify the contracts or saved proofs in the workspace, then run

```sh
./go-verify generate --workspace "$work" --link encoding/hex --func UUID.String "$pkg"
./go-verify check --workspace "$work" --link encoding/hex --func UUID.String "$pkg"
```

Use `check --no-cache` to rebuild without cached Lean artifacts.
[Verification workspaces](projects.md#verification-workspaces) explains
how to set this up for other packages.
