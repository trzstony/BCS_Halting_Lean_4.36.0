# Standalone rational-weighted CVY bit-reading game
The standalone emitter accepts an ordered list of nonnegative natural fractions (positive denominator for rational inputs). Its first component is the ordered public Bob bit-name catalogue; the second component is the dense executable table of weighted linear comparisons. The catalogue includes all coordinates even if their law mass is zero. The construction neither converts the rational probabilities into exponentially many repeated tickets nor smooths away zeros.

The mathematical strategy uses the precise manuscript field size and geometry. Native affine parametrizations replace the arbitrary line representatives in the PMF formula. For soundness, Alice's ordinary-line POVMs are pushed forward by affine substitution of their coefficient vectors, and the test law is unchanged up to the visible question relabeling. The original Bob bit POVMs and the normalized maximally entangled state are kept throughout. The typed CVY recovery gives one projective measurement and its exact transpose agreement. The packet link interprets both comparison matrices on their emitted binary basis, with exact presence or absence of designated public Bob tags.

Key modules:
- NativeStandaloneCVY: actual bit-polynomial emitter, every designated ID, exact arbitrary-weight table law.
- NativeStandaloneCVYQuantum: same-state projective soundness in the native parameters.
- NativeStandaloneCVYColumns: packet-matrix interpretation on arbitrary visible-name-dependent POVMs.
- NativeStandaloneCVYHonest: exact linear honest answers in the native coordinates.
- NativeStandaloneCVYRecovery, NativeStandaloneCVYPerfect, NativeStandaloneCVYResources: full numeric composition and bounds; use only after strict replay and focused axiom audit pass.

Replay with replay_standalone_cvy.sh against the pinned project libraries, or use the full dependency-ordered release replay. The manuscript's maximally entangled state is represented in Schmidt coordinates by the project's normalized density. The theorem does not make a claim about arbitrary mixed shared states in this bit-game lemma.

Strict focused runs already completed:
- NativeStandaloneCVY.fourth.log
- NativeStandaloneCVYQuantum.fourth.log
- NativeStandaloneCVYColumns.sixth.log
- NativeStandaloneCVYHonest.second.log
- NativeStandaloneCVYRecovery.third.log
All above use only propext, Classical.choice, and Quot.sound.
- NativeStandaloneCVYPerfect.fifth.log: fully numeric perfectness of the
  emitted table, using independent linear honest answers at the visible
  numeric IDs and the designated coordinate linear map, standard axioms.
- NativeStandaloneCVYCounts.first.log checks polynomial test count in k
  alone. The upper bound uses the all-one dummy input, which is not a
  substituted probability law in soundness or completeness.
- NativeStandaloneCVYResources.final.log checks logarithmic emitted
  dimensions and exact catalogue lengths. The explicit common bound
  is 3168 × ceil(log₂(k+1)); Alice's serialized answer width is exactly
  (s+1)e where e is the native binary field exponent. Bob and comparison
  widths are either e or 1. Each Alice question list has at most one
  entry per test and Bob has at most one per test plus the k designated
  questions; repeated names need not increase the unique question count.
- NativeCVYGeometryExact.exists_emitted establishes that the modulus
  used by the native producer exists for every k; the theorem-facing
  field witness identifies the actual output of the computation.
