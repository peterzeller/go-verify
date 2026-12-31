// Package source describes where numbers come from.
package source

type Source interface{ Next() int }

func Skip(s Source) { s.Next() }
