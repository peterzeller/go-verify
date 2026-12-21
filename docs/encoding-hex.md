# Go 1.24.4 encoding/hex

Start with [**hex.goverify**](../testdata/hex/hex.goverify). It contains
the complete functional contracts. The pure functions `lower` and `digit`
define the ASCII conversions. The predicates describe the output bytes,
valid input, the first error, the untouched suffix and the order in which
the two slices can overlap. The two `func` declarations at the end select
the guarantees for each operation.

Run the [case study](../hex_test.go) at the repository root with Go 1.24.4
and Lean 4.24.0 on PATH.

```sh
go test -count=1 -timeout 15m -v -run '^TestHex' .
```

The default run reads the installed standard library and writes only temporary
files. For repeated runs in a trusted checkout, use the same persistent
Lake cache as the CI fixtures. The proof audit and differential checks
share one build request.

```sh
lake -d testdata/lake/core --rehash build
GOVERIFY_TEST_LAKE=1 go test -count=1 -timeout 15m -v -run '^TestHex' .
```

The test fails on a change to the pinned `hex.go`. Review the translation
against [the upstream source](https://github.com/golang/go/blob/go1.24.4/src/encoding/hex/hex.go)
before updating the pin.

### Replaying the CLI check

After the cached run above, the following Bash commands assemble standalone
proof files from the same modules and the extracted tables. The temporary
module leaves the standard library untouched.

```bash
pkg=$(mktemp -d)
cp "$(go env GOROOT)/src/encoding/hex/hex.go" testdata/hex/hex.goverify "$pkg/"
printf 'module example.local/hex\n\ngo 1.24.4\n' > "$pkg/go.mod"
go run . generate "$pkg"
for fn in Encode Decode; do
  {
    echo "import Generated.$fn"
    sed '/^import /d' .lake/checks/TestHexProof-codec/Generated/HexTables.lean \
      testdata/hex/Hex{Spec,Program,Lemmas,Contract,$fn}.lean
  } > "$pkg/proofs/$fn.lean"
done
go run . check "$pkg"
```

Expect `VERIFIED` for `Encode` and `CONDITIONAL` for `Decode`. The latter
causes a nonzero exit. The shared test above also audits round-trip
correctness and compares execution with native Go.

## What the proof says

Both theorems use [GV.Mem.TotalCorrect](../lean/Memory.lean). They quantify
over arbitrary valid 64-bit slice descriptors and heaps, including empty
and nil slices. The GoVerify contracts require read permission for the
source and full write permission for the visible destination slice. The
model assumes ordinary race-free access.

| Function | Required destination **length** | Result under the ordering condition below |
| --- | --- | --- |
| [Encode](../testdata/hex/HexEncode.lean) | At least twice the source length | Exactly two lowercase ASCII hex digits per byte, most significant digit first |
| [Decode](../testdata/hex/HexDecode.lean) | At least the source length divided by two, rounded down | Exactly the decoded prefix, its length and the first error, if any |

The sizes above are mathematical, with no machine overflow. For example,
the encode check can be written as `len(src) <= len(dst)/2`. Capacity
alone cannot authorize an indexed store. With these permissions and sizes,
the programs terminate, all reads and writes are safe, counters stay
representable and bytes beyond the returned count stay unchanged. These
safety guarantees allow arbitrary overlap.

For the functional results, each source byte must still be intact when
read. The predicates `encodeOrder` and `decodeOrder` use
[`sameSlot`](goverify.md#locations-and-error-values) to require that the
destination slots written before reading byte `k` miss its address.
There are `2*k` such slots for encoding and `k/2` for decoding. Disjoint
buffers suffice. The theorem `inPlace` proves that decoding with the same
starting address also satisfies this condition.

The [abstract specification](../testdata/hex/hex.goverify) uses ASCII
ranges, division and remainder. Valid input has even byte length and
contains only `0-9`, `a-f` or `A-F`. For valid input, decoding returns
`(len(src)/2, nil)`. For malformed input the model returns the first
invalid byte as `InvalidByteError`, or `ErrLength` if the only problem is
an unpaired valid digit. The erroneous pair contributes no byte.
[Round-trip correctness](../testdata/hex/HexRoundTrip.lean) follows
from the two postconditions when Decode receives the exact encoded
prefix. Every recovered byte equals the corresponding original byte.

## Proof boundary

- The standard CLI automatically translates and proves implicit safety for
  `EncodedLen`, `DecodedLen` and `toChar`. Integer overflow in Go length
  arithmetic can wrap. Safety alone gives no guarantee of a useful allocation size.
- The fixture copies unmodified Go source into a temporary module and adds
  [sidecar contracts](../testdata/hex/hex.goverify). The normal translator
  generates both programs, including all table accesses, 64-bit counters,
  shifts, stores and early returns. The test extracts the constants separately
  for finite proofs about the tables. Lean checks the correspondence to the
  generated expressions and the arithmetic specification.
- Each `verified` theorem proves the full generated contract, including
  definedness of the expressions inside its postconditions. The Lean proofs
  use an [independent arithmetic characterization](../testdata/hex/HexSpec.lean)
  to reason about loop prefixes and derive the round trip. They check
  the two generated pure functions on all 256 bytes. The [auxiliary
  theorems](../testdata/hex/HexProgram.lean) also establish that the bodies
  need write permission only for the required destination prefix. The
  sidecar borrows the entire visible destination to compare its final
  suffix with the entry snapshot.
- **Decode is conditional.** The exported variable `hex.ErrLength` must
  remain a stable, comparable, non-nil sentinel distinct from the other
  modeled errors. The `assumes ErrLength`
  clause records this in the manifest and the CLI reports a conditional
  result with nonzero status. The model preserves the payload of
  `InvalidByteError` and distinguishes it from the sentinel and nil.
  It never calls `Error()`.
- Each codec passes the [standard theorem audit](../lean/Audit.lean).
  An [additional audit](../testdata/hex/HexAudit.lean) checks the stronger
  theorem, round trip and in-place result against the same axiom allowlist.
  The proofs trust the Go translator and the fidelity of the heap model.
- The native worker runs every clause on selected inputs. Regression tests
  change the specified alphabet and the byte reported on an invalid pair
  and require both incorrect specifications to fail.
- [Concrete comparisons](../testdata/hex/HexDiff.lean) execute the proved
  command trees on selected native test cases. The Go tests also check all
  256 input bytes for encoding, every possible pair for decoding and every
  trailing byte after a valid prefix. These tests complement the proofs.

## Limits and counterexamples

Unconditional panic freedom is false. Both `hex.Encode(nil, []byte{0})`
and `hex.Decode(nil, []byte("00"))` panic. Even valid hex can produce
an error if writes corrupt unread input. With `s := []byte("0042")`,
`hex.Decode(s[2:], s)` writes zero over the next digit and returns
`(1, hex.InvalidByteError(0))`. The tests reproduce both failure modes.

The 13 remaining declarations, including the append and string wrappers,
stream adapters and dump routines, have no safety proof here. They involve
additional assumptions about allocation, interfaces and external calls.
