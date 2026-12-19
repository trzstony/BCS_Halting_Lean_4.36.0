# Necessity of the dimension factor

The December 17 manuscript gives this example immediately after the proof of
`comp:simultaneous`. The endpoint is
`Papers.LowTotalDegree.Tuple.DimensionWitness.necessity_of_dimension`.
The manuscript's dimension is written `m+1` in Lean; `1 ≤ m` and `1 ≤ d`
give `d+1 ≤ (m+1)d`. The label type is any finite nonempty type and the
single component is indexed by `Unit`.

* `TupleDimensionWitnessData` constructs the identical deterministic
  strategies on a one-dimensional product state. Point answers are
  `x 0 ^ (d+1)`. On axis zero the reply is zero, on other axes it is the
  correct constant, and on a diagonal it is the literal bounded-degree
  coefficient restriction using the original canonical representative.
* `TupleDimensionWitness` checks all nine type pairs in the real sampler.
  The only rejecting branches are axis/point and point/axis at axis zero,
  each rejecting with conditional probability `1−1/q`. The unconditional
  rejection is exactly `2(1−1/q)/(9(m+1))`.
* `TupleDimensionWitnessDistance` uses `MvPolynomial.finSuccEquiv` to
  specialize a candidate to any first-axis fiber. The specialization has
  degree at most `d`; `X^(d+1)` has degree exactly `d+1`; therefore
  each fiber has at most `d+1` agreements, giving distance at least
  `1−(d+1)/q` against every legal word. In fact, only the candidate's
  degree bound in the first coordinate is used for the distance estimate.

Pinned replay:
```sh
lake build Papers.LowTotalDegree.TupleDimensionWitness
lake env lean Verification/BCSTupleDimensionWitnessAxioms.lean
```
