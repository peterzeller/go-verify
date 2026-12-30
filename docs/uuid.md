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
| [encodeHex](../testdata/uuid/uuid.goverify) | With read permission for 16 input bytes and write permission for the first 36 bytes of the destination, the output has the specified format. The permissions rule out an overlap, and every later destination byte stays the same. |
| [UUID.MarshalText](../testdata/uuid/marshal.goverify) | Returns the formatted bytes with length and capacity 36 for a 16-byte input. Other lengths return a nil slice. The error is always nil. |
| [UUID.String](../testdata/uuid/uuid.goverify) | Returns the formatted string for a 16-byte input and the empty string for every other length. |

Both methods only borrow the receiver for reading. They write to a local array, for which they hold the full permission. Their proofs come from the [search](../antt/README.md#the-search).

`encodeHex` composes five calls of `hex.Encode` with four single-byte writes. Each call borrows its own part of the destination, so the digits written earlier survive the later calls. The [saved proof](../testdata/uuid/proofs/encodeHex.antt) treats the five parts of the input separately. The checker also proves the linked [Encode contract](../testdata/hex/hex.goverify) against the imported implementation and audits all proofs. There is no assumed external contract or error sentinel on this path. The Go translation, helper linking and the heap model are trusted. See [the trust boundary](../README.md#scope-and-trust).

## Reproduce the check

From the repository root with [Go 1.26](encoding-hex.md) and [`ANTT_HOME`](../README.md#quick-start) set, run

```sh
go test -count=1 -timeout 15m -v -run '^TestUUID' .
```

The test dependency is pinned by `go.mod` and `go.sum`. The test copies
the contract files, which share the definitions in `format.goverify`, adds the
contract of `hex.Encode`, and runs the ordinary CLI code on the original
package. The native tests execute the
pinned Go code. Only run them on trusted packages.

To keep the verification files for editing, use a fresh workspace. The
short test creates it and generates the models without running antt.
It refuses to overwrite an existing workspace.

```sh
go build -o go-verify .
work="$(mktemp -d)/verification"
GOVERIFY_UUID_WORKSPACE="$work" go test -short -count=1 -run '^TestUUIDProof$' .
pkg="$(go list -m -f '{{.Dir}}' github.com/pborman/uuid)"
./go-verify check --workspace "$work" --link encoding/hex "$pkg"
```

Expect `verified=3` in the summary and exit status 0. Add `--verbose` to
see each result. For a focused edit,
modify the contracts or saved proofs in the workspace, then run

```sh
./go-verify generate --workspace "$work" --link encoding/hex --func UUID.String "$pkg"
./go-verify check --workspace "$work" --link encoding/hex --func UUID.String "$pkg"
```

Use `check --no-cache` to check everything without a cache.
[Verification workspaces](projects.md#verification-workspaces) explains
how to set this up for other packages.
