# Cook–Levin source-runtime adapters

The active native modules implement the original binary-preorder tree
wire. A leaf is one zero bit; a pair is a one bit followed by its two
children. A first-hit scan proves that a complete subtree is split
exactly from its suffix, and exposes both serialized children without
converting the tree to a different representation. A finite streaming
decoder recognizes the bit-list wire, and the binary-to-unary conversion
uses a public cap, so malformed large indices cannot cause unbounded
output expansion. The input constructor writes the fixed describer header
and both original-question words with the exact tree separators.

The separate legacy-compatibility replay checks these formats against
the cited MIPRE definitions themselves. It also proves equality of every
Boolean gate value, preservation of gate order and valid earlier
references, the last-gate output convention, an exact machine-step and
run translation into pinned CSLib, and a native clock/workspace
certificate for legacy transducers. The legacy namespace is isolated so
the old and new CSLib declarations can coexist. This replay does not
replace either program's rules by a related model.

Active native replay:
    lake build Papers.LowTotalDegree.TupleNativeSourceDescInput Papers.LowTotalDegree.TupleNativeSourceNatRead
    lake env lean Verification/TupleNativeSourceWireAxioms.lean

The published interpreter's specialization loads seven tapes and emits a
Boolean decision. The reusable arity-one translation is not a claim that
that specialization already computes the describer's output tree. The
remaining application needs a prepared input configuration and a tree
output routine around the published interpreter simulation, plus the
native list-of-gates reader. These are separate from the fully checked
conditional answer-reduction verifier.

The isolated packed-input extension removes the arity-one restriction
from the already-initialized simulation. It stores each of the seven
bounded read-only inputs on an additional native work tape, with separate
internal left and right boundary markers. It proves exact read and clamp
laws, then exact equality of the native simulation after every number
of steps with the old configurations and output. The specialization
uses the actual `MIPRE.TM.Interp.U`, including its six original work
tapes. The prepared configuration is an input to this theorem; it does
not assert a loader or change the interpreter's Boolean output policy.
