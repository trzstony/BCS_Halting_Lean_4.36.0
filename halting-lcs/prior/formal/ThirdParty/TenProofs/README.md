The model in Papers/LowTotalDegree/BCSHalting/UpstreamGame.lean is extracted from the first section of MIPRE/Background/Repetition/TenProofs/QuantumParallelRepetition/Part01.lean at vidick/MIPRE-formalization commit 5926bdff5db621f44682a101007ef2fe3ae8d970. That file was adapted from openai/ten-proofs commit 94bc0feb. The original copyright notice is retained. The extraction preserves definitions, statements and proofs; it changes only imports and module layout. Apache-2.0 license is included.

The corresponding repetition proof is ported in
Papers/LowTotalDegree/BCSHalting/RepetitionProof/Part01.lean through Part08.lean
from the same upstream revision. Part01 imports UpstreamGame instead of
redeclaring the game model. The port narrows Mathlib imports, adds explicit
imports where the former umbrella supplied lemmas or instances, and repairs
several elaboration steps for Lean 4.36.0. Legacy style and deprecation
warnings are permitted in the eight vendor files only. No theorem statement
is changed. The theorem consumed is
QuantumParallelRepetition.distributionUniformExponential, audited together
with its application in Verification/BCSRepetitionTheoremAxioms.lean.

The BCS application uses an executable rational lower bound on the actual
gap, weakened once more by the product of the two answer cardinalities.
This covers unfixed answer widths and preserves the strict 10^-6 target.
It is a port of a general entangled repetition theorem, not of the exact
Dinur–Steurer–Vidick inequality cited in the manuscript. The base gap and
the correctness of the particular BCS compiler are separate obligations.
