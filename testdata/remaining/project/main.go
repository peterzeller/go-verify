package project

import "example.org/project/internal/lib"

func Same(x lib.N) int { return x }

type T struct{}

func (*T) Same()      {}
func Other(x int) int { return x }
func init()           {}
func _()              {}
