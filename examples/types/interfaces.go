package types

import "errors"

var ErrEmpty = errors.New("empty")

type Code int

func (c Code) Error() string { return "code" }

type Shape interface{ Area() int }

type Square struct{ Side int }

func (s Square) Area() int { return s.Side * s.Side }

type Entry struct {
	Value any
	Err   error
}

func Store(e *Entry, x int, err error) {
	e.Value = x
	e.Err = err
}

func Fail(e *Entry, code Code) {
	e.Err = code
	e.Value = nil
}

func Unpack(v any) int {
	if n, ok := v.(int); ok {
		return n
	}
	return -1
}

func Boxed(p *Point) any { return p }

func Must(v any) string { return v.(string) }

func AsShape(sq Square) Shape {
	var s Shape = sq
	return s
}

func Side(s Shape) int {
	sq, ok := s.(Square)
	if !ok {
		return 0
	}
	return sq.Side
}

func Same(sq Square) int { return AsShape(sq).(Square).Side }

func Collect(list []any, x uint8) []any { return append(list, x) }

func Check(err error) bool { return err != nil }

func Report(n int) error {
	var err error
	if n == 0 {
		err = Code(n)
	}
	return err
}
