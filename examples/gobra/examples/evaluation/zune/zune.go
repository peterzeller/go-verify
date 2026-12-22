// Ported from the Gobra test regressions/examples/evaluation/zune.gobra.

package zune

func isLeapYear(year int) bool {
	return year%4 == 0 && (year%100 != 0 || year%400 == 0)
}

const originYear = 1980

func convertDaysFixed(totalDays int) (days int, year int) {
	days = totalDays
	year = originYear
	for (isLeapYear(year) && 366 < days) || (!isLeapYear(year) && 365 < days) {
		variant := days
		assert(variant >= 0)
		if isLeapYear(year) {
			days -= 366
		} else {
			days -= 365
		}
		year += 1
		assert(days < variant)
	}
	return
}

func convertDaysFixedWithSomeInvariants(totalDays int) (days int, year int) {
	days = totalDays
	year = originYear
	for (isLeapYear(year) && 366 < days) || (!isLeapYear(year) && 365 < days) {
		variant := days
		assert(variant >= 0)
		if isLeapYear(year) {
			days -= 366
		} else {
			days -= 365
		}
		year += 1
		assert(days < variant)
	}
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
