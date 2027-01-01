// Package switches shows switch statements.
package switches

// Days picks a case by value. The default can stand anywhere.
func Days(month int, leap bool) (days int) {
	switch month {
	default:
		days = 31
	case 2:
		days = 28
		if leap {
			days = 29
		}
	case 4, 6, 9, 11:
		days = 30
	}
	return
}

// Grade picks the first case that holds.
func Grade(points int) string {
	switch {
	case points >= 90:
		return "A"
	case points >= 50:
		return "B"
	}
	return "C"
}

// Access lets each role do everything that the ones after it can do.
func Access(role string) (read, write, admin bool) {
	switch role {
	case "admin":
		admin = true
		fallthrough
	case "editor":
		write = true
		fallthrough
	case "viewer":
		read = true
	}
	return
}

type Queue struct{ size int }

func (q *Queue) grow() int {
	q.size++
	return q.size
}

// Grow calls grow once, before it compares the result with the cases.
func (q *Queue) Grow(limit int) bool {
	switch q.grow() {
	case limit, limit + 1:
		q.size = limit
		return false
	}
	return true
}

// Largest skips negative numbers. The break leaves the switch and not the
// loop, so count still goes up.
func Largest(xs []int) (largest, count int) {
	for _, x := range xs {
		switch {
		case x < 0:
			continue
		case x <= largest:
			break
		default:
			largest = x
		}
		count++
	}
	return
}

// Size picks a case by dynamic type. In a case with one type, v has that type.
func Size(x any) int {
	switch v := x.(type) {
	case nil:
		return 0
	case string:
		return len(v)
	case []int:
		return 8 * len(v)
	case bool, *int:
		return 8
	}
	return -1
}
