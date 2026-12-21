# Go 1.24.4 encoding/hex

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

## What the proof says

Both theorems use [GV.Mem.TotalCorrect](../lean/Memory.lean). They quantify
over arbitrary valid 64-bit slice descriptors and heaps, including empty
and nil slices. The caller must provide read permission for the source
and full write permission for the required destination prefix. The model
assumes ordinary race-free access.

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
read. [Ordered](../testdata/hex/HexProgram.lean) requires that the
destination slots written before reading byte `k` miss its address.
There are `2*k` such slots for encoding and `k/2` for decoding. Disjoint
buffers suffice. The theorem `inPlace` proves that decoding with the same
starting address also satisfies this condition.

The [abstract specification](../testdata/hex/HexSpec.lean) uses ASCII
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
- The CLI cannot yet translate the complete codec bodies. The
  [two command trees](../testdata/hex/HexProgram.lean) are a **manual
  translation**. The test extracts the lookup tables from the type-checked
  Go constants. Lean checks the table entries and byte operations over
  their entire finite domains. Guarded natural counters model nonnegative
  Go integers. The error model distinguishes nil, the standard length
  sentinel and an invalid byte, assuming `hex.ErrLength` retains its
  initialized value.
- The [independent audit](../testdata/hex/HexAudit.lean) checks both theorem
  types and the transitive axiom allowlist. The proof trusts the mapping
  from Go to the model and the model's fidelity. The source pin detects
  drift but cannot establish that the translation is faithful.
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
