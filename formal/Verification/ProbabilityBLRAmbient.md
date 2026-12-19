# §7: ambient commutative von Neumann algebra

- `ProbabilityBLRNormalMass.complete_hamming` constructs the actual Hamming
  metric from a faithful finitely additive normalized mass and proves
  completeness from countable joins and normality. For a Cauchy sequence
  it extracts a subsequence with summable successive distances. If `E_k`
  is the join of the tail symmetric differences, all later terms agree
  with the kth term off `E_k`. The join of the lower envelopes
  `a_k \ E_k` is between `a_k \ E_k` and `a_k ⊔ E_k` for every k.
  The normal-mass union bound gives convergence. Completeness is not a
  hypothesis.
- `ProbabilityBLRAmbientProjections.projectionJoin_isLUB` uses Mathlib's
  Boolean algebra on the idempotents of the actual commutative operator
  algebra. They are all star projections; their order is range inclusion.
  The countable join is the orthogonal projection onto the closed span of
  the ranges. Its range is invariant under the commutant, so this
  projection belongs to the original concrete double-commutant algebra.
- `ProbabilityBLRAmbientCorrection.correction_and_separation` instantiates
  the abstract correction and separation theorem in that projection
  algebra. It assumes a normalized positive faithful trace and its usual
  countable increasing-projection continuity, the only part of normality
  needed. Commutativity makes traciality automatic. A trace-preserving
  action with scalar fixed elements gives the required action with no
  nontrivial fixed projections. Neither a spatial presentation nor
  tracial (L^2) completeness is assumed.
- `ProbabilityBLRAmbientSigns` identifies the projections with precisely
  the signs (1-2p), and checks symmetric difference versus multiplication,
  equivariance, and the trace formula for Hamming distance. This is the
  negative-event interpretation of the manuscript's signs and defects.

Audit surface: `Verification/ProbabilityBLRAmbientAxioms.lean`.

The four staged source modules passed direct pinned Lean 4.36.0 replay
with implicit-variable synthesis disabled and warnings treated as
errors. The focused audit can be replayed with:

```sh
lake env lean Verification/ProbabilityBLRAmbientAxioms.lean
```

All nine audited endpoints depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

The combined focused native Lake build passed 12,847 jobs, including the
concrete ambient correction endpoint. The companion ambient sign target
then passed 10,057 jobs.
