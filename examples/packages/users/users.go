// Package users takes a number for each user, the first one when the program
// starts.
package users

import "github.com/peterzeller/go-verify/examples/packages/ids"

type User struct {
	Name string
	id   int
}

var admin int

func init() { admin = ids.Fresh() }

func Admin() int { return admin }

func New(name string) *User { return &User{name, ids.Fresh()} }

func (u *User) ID() int { return u.id }
