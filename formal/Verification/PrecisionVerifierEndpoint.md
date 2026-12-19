# Fixed verifier endpoint for main.tex Theorem 2

The exact output-facing theorem is
`PrecisionVerifierEndpoint.exists_pinned_output_of_reconstruction`.
It uses the original `PrecisionFixedVerifier.UniformCutoff`, supplied
by `PrecisionUniformFromRankModel.uniform_cutoff` from
`AmbientReconstruction`. The cutoff is stated on the original tested
unitary words, not on games or their values. This sequence avoids a
game-level premise equivalent to the conclusion. The output uses one
precision for every tape of the fixed machine, a fixed labelled
GF(2^13), and one rational repetition coefficient.

* `PositiveVerifierWire.normalized` and `.wireWeight_eq`: discard only
  zero-mass rows. Every emitted row has positive rational mass and three
  distinct slots; the weights still sum to one and the resulting
  uniform-slot law is identical, even with duplicate visible rows.
* `PrecisionVerifierEndpoint.exact_verifier`: realized perfect
  finite-dimensional strategy in the yes case and unrestricted
  entangled value at most 914/1000 in the no case.
* `SerializedProjectiveRecovery.projective_recovery`: recover from
  the serialized verifier, undoing its slope-name permutation without
  changing a state or win probability.
* `BaseRepeatedProjectiveRecovery.recover_serialized_repetition`:
  obtain a projective strategy on precisely the same two spaces and
  density matrix, now for literal independent repetition of the original
  base linear-system game. The accepted-outcome transport is deterministic
  and preserves projectivity by grouping existing projectors. The exact
  rejection factor is 52000 times the checked recovery constant.

Still separate: the ambient rank reconstruction for the original H
commutant; relating a primitive numeric row emitter to this exact list of
rows; a single fixed universal TM0 and computable tape encoder for varying
machine/input pairs; and the RE upper bound for the exact output game
model. The public lower semidecider is for its own GameData convention.
Its equal-question synchrony clause can be avoided via disjoint tagged
question alphabets, but the value-preserving description conversion,
including answer padding, denominator clearing, and strategy-model
equivalence, is required before application. The existing common
Naimark and purification proofs can be reused on that last part.

Pinned Lake build: `precision-verifier-endpoint-fifth.log`.
Audit source: `PrecisionVerifierEndpointAxioms.lean`.
