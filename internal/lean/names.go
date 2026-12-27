package lean

import (
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
)

// A parameter of a Go function is a bound variable of the Lean term, so it
// would hide a definition of the same name that the printer refers to. Go
// even allows a parameter called true. The printer renames such a parameter,
// and checkNames makes sure that no name is missing here.
var reserved = nameSet(`
	Access And Arr BEq BitVec Bool Bytes Cmd Complement Contract Dict DictOf Eq Expr False Float Float32 GE GT GV Generated
	HAdd HAnd HAppend HDiv HMod HMul HOr HShiftLeft HShiftRight HSub HXor IO Iface Int LE LT List Loc LoopResult Meets Mem
	Membership Memory Multiset MultisetOf Nat Ne Neg Option Or Owned Prod Program Prop Ref Runner Seq Set SetOf Slice String True
	Type UInt32 UInt64 UInt8 Unit Val Vars World
	appendCmd between both byteAt byteSlice byteString cells checkRegion decide default dictContents either
	element elements eval every false finalWorld freshSlice indices initialWorld integers items ite lift1 lift2 limit listed loadAll loadField lookup
	max maxWord members min minWord naturals noEntries none pure rangeLoop read seqAt seqSlice seqWith smaller some subslice true word wordLimit world writes zeros`)

// Keywords, field labels and names that are only used where no parameter is
// in scope.
var unscoped = nameSet(`
	B abbrev argNames args body by concrete def deps do else end example fun gives go_helpers go_mem_define go_mem_export go_mem_owned go_mem_recursive go_mem_same heap helperNames if import in
	instance keeps kernel let main match namespace noncomputable observe open out partial_fixpoint post pre program reads section spec structure
	takes termination_by then theorem vars where with`)

func nameSet(names string) map[string]bool {
	out := make(map[string]bool)
	for _, name := range strings.Fields(names) {
		out[name] = true
	}
	return out
}

func isReserved(name string) bool {
	if reserved[name] {
		return true
	}
	base := strings.TrimRight(name, "0123456789")
	switch base {
	case "helper", "Vars", "body", "GVCase":
		return true
	}
	return false
}

func identStart(c byte) bool {
	return c == '_' || 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z'
}

func identPart(c byte) bool { return identStart(c) || c == '\'' || '0' <= c && c <= '9' }

// checkNames rejects a module that refers to a name which is not listed.
// Names from the Go program are quoted.
func checkNames(src string) string {
	for i := 0; i < len(src); {
		switch {
		case strings.HasPrefix(src[i:], "«"):
			i = after(src, i, "»")
		case strings.HasPrefix(src[i:], "--"):
			i = after(src, i, "\n")
		case src[i] == '"':
			for i++; i < len(src) && src[i] != '"'; i++ {
				if src[i] == '\\' {
					i++
				}
			}
			i++
		case identPart(src[i]):
			start := i
			for i < len(src) && identPart(src[i]) {
				i++
			}
			name := src[start:i]
			if !identStart(name[0]) || name == "_" || start > 0 && src[start-1] == '.' {
				continue
			}
			if !isReserved(name) && !unscoped[name] {
				guard.Reject("the name %s of the Lean printer is not listed", name)
			}
		default:
			i++
		}
	}
	return src
}

// after returns the position behind the next occurrence of end.
func after(src string, i int, end string) int {
	n := strings.Index(src[i:], end)
	if n < 0 {
		return len(src)
	}
	return i + n + len(end)
}
