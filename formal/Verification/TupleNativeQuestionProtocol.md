# Native question generation and the two-phase answer protocol

* The visible Alice line word consists of the original seed, the raw
  direction, and the representative with zero first pivot coordinate.
  The zero direction emits an all-zero representative. The native program
  computes the same shared pivot scalar and performs coefficientwise
  subtraction as the counted implementation.
* In the two original-prediction branches the source's exact opaque
  question word appears followed by the canonical contiguous address
  block. The other three prediction branches show the seed and their
  selected address; the final two tags have no payload. Bob receives
  exactly the seed and the full point, independent of direction and tag.
* The paired native implementation sends these exact visible words and
  uses the same hidden tape for deterministic acceptance. The equality
  holds before averaging and for arbitrary reply words, including
  malformed submissions. It also transports joint averages with replies
  depending on their respective visible packets.
* The native source interface requires actual polynomial-time original
  question procedures on the fixed-width seed and an actual
  polynomial-time circuit constructor. It does not infer time from a
  counted callback or from the size of its output.

Pinned replay for the deterministic core:
    lake build Papers.LowTotalDegree.TupleNativeAnswerProtocol

The exact non-disclosure statements are the factorization through the
original question words, Bob's independence from direction and tag,
and Alice's invariance under translation along the private line
coordinate. The deterministic protocol does not inspect replies while
constructing questions.

    lake env lean Verification/TupleNativeQuestionEmissionAxioms.lean

`TupleNativeFairCoinSampler` gives the strict native fair-coin machine
for the public bit count and for the exposed question computation. Its
coin count is exactly the single disjoint seed/tag/point/direction tape,
with the explicit polynomial bound proved from the public layout. The
projection theorem removes all retained private state from emitted words.

`TupleNativeFairCoinQuestions` proves equality of the actual joint
PMFs, including acceptance computed using the same tape and replies
formed from the emitted question words. `TupleNativeAnswerSoundness`
identifies the native rejection functional with the existing one,
yielding the original `950 + 5200 K_(6R)` comparison on the same state.
`TupleNativeAnswerCompleteness` uses the existing exact typed question
parsers to transport perfect strategies onto the emitted packets.
Projectivity, copy consistency and supported-pair commutation are retained
on the original state.

The program hypotheses are explicit native source question codecs and
an explicit native circuit constructor. The cited MIPRE Cook–Levin
describer has a checked program in MIPRE's own cost model. Its concrete
compilation and encoding bridge to the CSLib native interface is distinct
from this conditional implementation.

`TupleNativeAnswerRank` transports the exact least-Schmidt-rank
inequality to strategies that see the emitted native packets. The proof
also handles an unattained threshold with rank infinity.

Targeted replay:
    lake build Papers.LowTotalDegree.TupleNativeFairCoinQuestions Papers.LowTotalDegree.TupleNativeAnswerCompleteness Papers.LowTotalDegree.TupleNativeAnswerRank
    lake env lean Verification/TupleNativeQuestionProtocolAxioms.lean
