package hex

// roundTrip encodes src into tmp and decodes the result into dst.
func roundTrip(dst, tmp, src []byte) (int, error) {
	n := Encode(tmp, src)
	return Decode(dst, tmp[:n])
}

// decodeOK reports success as a boolean, which the comparison of Go with
// the model can exchange.
func decodeOK(dst, src []byte) (int, bool) {
	n, err := Decode(dst, src)
	return n, err == nil
}
