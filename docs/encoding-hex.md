# Go 1.24.4 encoding/hex

Start with [**hex.goverify**](../testdata/hex/hex.goverify), which contains the complete contracts of `Encode` and `Decode`. The definitions `lower` and `digit` define the ASCII conversions. The others describe the output bytes, valid input and the first error.

Run the [case study](../hex_test.go) at the repository root with Go 1.26.0 and Lean 4.24.0 on PATH. Go 1.24.4 to 1.26 ship the same `hex.go`. Go 1.27 rewrote the loop of `Decode`, so the contract and proof don't fit it. With a newer Go installed, set `GOTOOLCHAIN=go1.26.0`.

```sh
go test -count=1 -timeout 30m -v -run '^TestHex' .
```

The default run reads the installed standard library and writes only temporary files. For repeated runs in a trusted checkout, use the same persistent Lake cache as CI.

```sh
lake -d testdata/lake/core --rehash build
GOVERIFY_TEST_LAKE=1 go test -count=1 -timeout 30m -v -run '^TestHex' .
```

For the [eight antt comparison cases](../testdata/hex/differential.json), run `ANTT_HOME=/path/to/rattle/antt go test -count=1 -run '^TestAnttRemaining$/^HexDifferential$' .`. The [reference computation](../testdata/hex/Differential.antt) uses the translated digit functions and models the loops over lists. The test compares return values and the complete destination buffer with the native Go worker.

The test fails on a change to the pinned `hex.go`. Review the translation against [the upstream source](https://github.com/golang/go/blob/go1.24.4/src/encoding/hex/hex.go) before updating the pin.

### Use the CLI

These commands check the unmodified library source with the same contracts and [saved proofs](../testdata/hex/proofs).

```bash
pkg=$(mktemp -d)
cp "$(go env GOROOT)/src/encoding/hex/hex.go" testdata/hex/hex.goverify "$pkg/"
printf 'module example.local/hex\n\ngo 1.24.4\n' > "$pkg/go.mod"
mkdir "$pkg/proofs" && cp testdata/hex/proofs/Decode.lean "$pkg/proofs/"
go run . generate "$pkg"
go run . check "$pkg"
```

Expect `CONDITIONAL` for `Decode`, which causes a nonzero exit, and `verified=1 conditional=1` in the summary. Add `--verbose` to `check` to see `VERIFIED` for `Encode`. The checks take several minutes, most of it for `Decode`.

## What the proof says

Both theorems use [GV.Mem.TotalCorrect](../lean/Memory.lean). They hold for all 64-bit slices and heaps, including empty and nil slices.

| Function | What the caller provides | Result |
| --- | --- | --- |
| `Encode` | Read permission for `src` and write permission for the first `2 * len(src)` bytes of `dst` | Two lowercase hex digits per byte, most significant digit first |
| `Decode` | Read permission for `src` and write permission for the first `len(src) / 2` bytes of `dst` | The decoded prefix, its length and the first error, if any |

- **No overlap.** The [permissions](goverify.md#permissions-are-counted) imply that `src` shares no byte with the part of `dst` that is written. The contracts need no condition about addresses.
- **Nothing else changes.** Bytes of `dst` after the output stay the same, because the functions have no permission for them.
- **The size check is exact.** `integer(len(src)) * 2 <= len(dst)` can't overflow.
- **Errors.** Valid input has even length and contains only `0-9`, `a-f` and `A-F`. For malformed input `Decode` returns the first invalid byte as `InvalidByteError`, or `ErrLength` if the only problem is an unpaired digit. The erroneous pair contributes no byte.

[`roundTrip`](../testdata/hex/client.go) encodes a slice and decodes the result. Its [contract](../testdata/hex/client.goverify) says that this returns the original bytes. The proof uses only the two contracts.

## Proof boundary

- The CLI proves implicit safety for `EncodedLen`, `DecodedLen` and `toChar`. Integer overflow in Go length arithmetic can wrap, so safety alone gives no useful allocation size.
- The translator handles the unmodified Go source, including the table lookups, counters, shifts, stores and early returns. `Encode` is proved automatically. The proof of `Decode` has manual steps that relate the lookup table to `digit`.
- **Decode is conditional.** The exported variable `hex.ErrLength` must remain a stable, comparable, non-nil sentinel distinct from the other modeled errors. The clause `assumes ErrLength` records this. The model keeps the payload of `InvalidByteError` and never calls `Error()`.
- All proofs pass the [standard theorem audit](../lean/Audit.lean). They trust the Go translator and the heap model.
- A test changes a digit in the specified alphabet and requires the false contract to stay unproved. [`go-verify test`](testing.md) also runs the clauses on sample inputs, and `--differential` compares the Lean programs with Go. Further Go tests cover all 256 bytes for encoding, every pair for decoding and every trailing byte after a valid prefix.

## Limits and counterexamples

Both `hex.Encode(nil, []byte{0})` and `hex.Decode(nil, []byte("00"))` panic. Even valid hex can produce an error if writes corrupt unread input. With `s := []byte("0042")`, `hex.Decode(s[2:], s)` writes zero over the next digit and returns `(1, hex.InvalidByteError(0))`. The tests reproduce both failures.

Decoding in place, `hex.Decode(buf, buf)`, works in Go but isn't covered by the contract. It would need a [named specification](goverify.md#named-specifications) that borrows a single slice.

The 13 remaining declarations, including the append and string wrappers, stream adapters and dump routines, have no safety proof here. They involve additional assumptions about allocation, interfaces and external calls.
