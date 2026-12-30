// Package readers reads from any io.Reader that ends.
package readers

import "io"

// source hands out its data one byte at a time.
type source struct {
	data []byte
	pos  int
}

func (s *source) Read(p []byte) (n int, err error) {
	if s.pos >= len(s.data) {
		return 0, io.EOF
	}
	if len(p) == 0 {
		return 0, nil
	}
	p[0] = s.data[s.pos]
	s.pos++
	return 1, nil
}

// Count reads r to its end and returns how many bytes it had.
func Count(r io.Reader, buf []byte) (int, error) {
	n := 0
	for {
		k, err := r.Read(buf)
		n += k
		if err == io.EOF {
			return n, nil
		}
		if err != nil {
			return n, err
		}
	}
}
