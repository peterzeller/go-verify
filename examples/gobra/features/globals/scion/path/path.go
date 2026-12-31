// Ported from the Gobra test regressions/features/globals/scion/path/path.go.

package path

import "github.com/peterzeller/go-verify/examples/gobra/features/globals/scion/monotonicset"

func RegisteredTypes() monotonicset.BoundedMonotonicSet {
	return registeredKeys
}

const maxPathType = 256

var registeredPaths [maxPathType]metadata

// gobra-diff[code]: this variable is added.
var registeredKeys = monotonicset.Alloc()

// Type indicates the type of the path contained in the SCION header.
type Type uint8

type metadata struct {
	inUse bool
	Metadata
}

func init() {

}

// Metadata defines a new SCION path type, used for dynamic SICON path type
// registration. The original definition contains an extra field named 'New'
// which stores a closure that allocates a new instance of the corresponding
// path type. To avoid complications with closures here, we ignore it.
type Metadata struct {
	Type Type
	Desc string
}

// gobra-diff[code]: added: `RegisteredTypes().DoesNotContainImpliesNotFContains(uint16(pathMeta.Type))`, `RegisteredTypes().Add(uint16(pathMeta.Type))`, `RegisteredTypes().ContainsImpliesFContains(uint16(pathMeta.Type))`.
func RegisterPath(pathMeta Metadata) {
	RegisteredTypes().DoesNotContainImpliesNotFContains(uint16(pathMeta.Type))
	pm := registeredPaths[pathMeta.Type]
	if pm.inUse {
		assert(false)
		panic("path type already registered")
	}
	RegisteredTypes().Add(uint16(pathMeta.Type))
	RegisteredTypes().ContainsImpliesFContains(uint16(pathMeta.Type))
	registeredPaths[pathMeta.Type].inUse = true
	registeredPaths[pathMeta.Type].Metadata = pathMeta
}

func (t Type) String() string {
	pm := registeredPaths[t]
	if !pm.inUse {
		return "UNKNOWN"
	}
	return pm.Desc
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
