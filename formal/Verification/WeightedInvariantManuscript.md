# General weighted invariant algebra, §6

This is independent of the existing actual tracial-center pipeline. It uses the
arbitrary positive finite probability weights in Lemma lem:partition; none
of the arguments reduce them to equal atom weights.

- WeightedInvariantEnergy verifies the complex Dirichlet-form inequalities
  for addition, scalar multiplication, adjoint, bounded products, and the
  estimate by twice weighted squared L² mass for reversible rows.
- WeightedInvariantAlgebra constructs the bounded sequence star algebra,
  its weighted L²-null ideal and actual star quotient. invariantAlgebra is a
  unital star subalgebra, and mem_invariantAlgebra_iff is exact and independent
  of the bounded representative.
- WeightedInvariantTrace gives the limiting weighted trace on this quotient,
  positive faithfulness, and the definite complex inner-product core.
- WeightedInvariantWalk defines the normalized coordinate Markov row and its
  complex (L^2) contraction. Its exact quotient walk has precisely
  `invariantAlgebra` for its bounded fixed points. This follows from the two
  bounds between the actual row-averaging defect and the Dirichlet energy.
- WeightedInvariantCompletion completes the definite trace core and takes the
  bounded real test cube into it. The lift's norm is at most one, and the
  weighted (L^2) coordinate distances converge to its Hilbert distances.
- WeightedInvariantCompletedWalk extends the quotient walk to a bounded
  operator on that actual Hilbert completion. `completedWalk_class_pow`
  intertwines every fixed power exactly with the coordinate Markov power.
- WeightedCompletedLaziness proves completed-space contraction and positivity
  from the manuscript's holding hypothesis. Removing the diagonal leaves the
  energy unchanged and at most half the probability weight in each row;
  reversibility gives symmetry of the exact trace form.
- WeightedInvariantBoundedClosure makes each bounded coordinate-constrained
  ball closed in the actual Hilbert completion. It diagonally selects a
  representative with the original uniform sup bound and preserves all
  coordinatewise constraints (e.g. literal block constancy). The hypothesis
  that the ultrafilter tends to infinity is used in the diagonal selection.
- WeightedSmoothingRealization closes the realization input of
  `WeightedCompletedSmoothing`: `WeightedInvariant.actualRealization`
  constructs the actual bounded real lift, norm and distance limits, the
  exact limit of the coordinate Dirichlet forms, and fixed-power intertwining.
  It uses arbitrary reversible positive finite probability weights. The
  separately verified lazy positivity result supplies the order hypothesis;
  the spectral gap in `exists_controls` remains the manuscript hypothesis.
- WeightedFixedVonNeumann and WeightedFixedDenseAlgebra prove a standalone
  concrete von Neumann closure mechanism. In an ambient concrete von Neumann
  algebra, if the algebraically fixed bounded multipliers and their cyclic
  vectors are dense in the Hilbert fixed vectors, continuity gives preservation
  by each such multiplier and its adjoint. The fixed algebra is then the
  intersection with the orthogonal projection's commutant, explicitly a
  double commutant. No von Neumann closure of the fixed algebra is assumed.

## Expanding partitions and the full bounded fixed algebra

- `WeightedPartitionVarianceSum.approximate_by_means` sums the certified
  held-block variance bounds using Cauchy–Schwarz. For a real test bounded by
  one, squared distance to the literal conditional block means is at most
  the exceptional mass plus `(√(2E) + 4B) / c`, with `E` the original energy,
  `B` the total boundary, and `c` the block expansion constant.
- `WeightedInvariant.invariantAlgebra_eq_blockAlgebra` treats real and
  imaginary parts separately and rescales an arbitrary uniformly bounded
  complex sequence. It proves the equality of the actual tracial quotient
  star algebras in both directions, with no generation-by-projections input.
- `WeightedInvariant.tendsto_weighted_relative_boundary` is the exact
  probability-weighted mean statement, including any zero-mass labels.
  `selected_held_fixed_scalar` proves that the actual normalized row walk
  on positive-weight finite selected subtypes has only scalar bounded fixed
  classes for the stated vanishing relative boundaries.
- `WeightedInvariant.partition_of_invariant_gap` takes the manuscript gap on
  the bounded classes relative to the orthogonal projection onto the closed
  span of the bounded fixed classes. It extends the gap by continuity and
  proves the equality of that projection with the actual Hilbert fixed-space
  projection under that gap. It then constructs the expanding partition,
  proves vanishing exceptional mass and total boundary, and derives the
  entire algebra equality and relative-boundary conclusion.
- `WeightedInvariant.weighted_expanding_partition` packages these statements
  and the selected-block scalarity on the actual restricted normalized row
  walk in a single endpoint. The finite partition is the family of nonempty
  fibers of its label; the label `none` denotes the possible exceptional set.
  Its pinned Lean 4.36.0 native target `WeightedPartitionManuscriptFinal`
  passed 7,855 jobs.

**Abstract algebra and its completion versus an ambient model.** The bounded
quotient is the actual normalized trace-null quotient, and the equality of its
fixed and block-constant subalgebras is exact. Under the stated gap their
closed Hilbert span is the full completed walk's fixed subspace. Neither
assertion constructs a concrete ambient operator representation or proves
weak-operator closedness there. The separate projection-commutant criterion
above concerns such a model only under its explicit ambient and density
hypotheses. The existing concrete tracial-center proof is unchanged.

Pinned Lean 4.36.0 native build target: `WeightedSmoothingRealization`
(7,825 jobs); additional native targets `WeightedCompletedLaziness`
(7,745 jobs), `WeightedInvariantBoundedClosure` (7,741 jobs), and
`WeightedFixedDenseAlgebra` (6,559 jobs). `Verification/WeightedInvariantAxioms.lean`
checks 24 endpoints and reports only `propext`, `Classical.choice`, and
`Quot.sound`.

The focused `Verification/WeightedPartitionAxioms.lean` audit checks 19
partition endpoints, including `partition_of_invariant_gap`,
`selected_held_fixed_scalar`, and `weighted_expanding_partition`. It found
exactly the same three standard axioms.
