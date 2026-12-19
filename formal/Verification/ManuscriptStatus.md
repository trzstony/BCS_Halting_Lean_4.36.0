# Revised main.tex verification status

This is an engineering and statement-fidelity inventory for the revised
December 17 source. A checked theorem here means Lean has accepted the
stated formalization. It does not by itself mean the prose statement and
all its side claims have been compared.

## Checked end to end

- **Theorem 1 (uniform line-versus-point test).**
  `BCSHalting.sharp_line_absolute` and its finite-seed variant give the
  three original-space bounds. The finite-field cardinality specialization
  does not assume the classical bound. `RevisedTensorProofRoute.lean`
  and `RevisedTensorTraceAudit.lean` record the revised dependency path.
- **Theorem 2 (three-variable perfect completeness and constant gap).**
  `BCSHalting.Theorem2Sharp.exists_pinned_sharp_paired_output` provides the exact
  native computable verifier with positive rational weights, uniform
  incidence slot, attained perfect completeness, 0.914 unrestricted
  soundness, and exact 52,000 Bη same-state projective recovery for literal
  parallel repetition. The earlier `Theorem2.exists_pinned_paired_output`
  retains its compatible big-O interface. `VidickWirePromiseTheorem.wire_promise_re_complete`
  independently discharges RE membership of the wire promise and
  computable many-one hardness. See `Theorem2.md` for statement
  correspondence and the native audit. `RecoverySharpConstant.projective_recovery`
  and `recover_serialized_repetition` verify the precise 52,000 Bη bound
  with B = 2(12K+9)K₃, on the original state and both original spaces.
- **Compactly attained sharp constants.**
  `SharpClassicalDependence.optimal_constants_comparison`,
  `Ropt_mem` and `Kopt_mem` give the two bounds and the optimal
  constants. `ClassicalPairSharpness` checks the literal marked-pair
  example and proves that the classical constants are unbounded.
- **Restricted lists.**
  `RestrictedBlockLists.restricted_list_values` gives the exact sharp
  sandwich, and `restricted_attained_perfection` gives actual perfect play.
- **A finite presentation with a separated word.**
  `BCSHalting.MarkedPresentationEndpoint.exists_universal_group_reduction`
  emits the presentation, distinguished word, and positive tolerance,
  gives a finite PresentedGroup quotient in the halting case and the
  strict normalized finite-dimensional obstruction in the nonhalting
  case.
- **Marked finite-quotient promise corollary.**
  `BCSHalting.MarkedPromiseCompleteness.marked_promise_re_complete` proves
  the uniform semidecision by permutation certificates, certifies the
  actual quotient, separates it from the exact no-case, and reduces every
  RE predicate. The pinned build and separate axiom audit pass.
- **Simultaneous individual-degree and dimension dependence.**
  `Tuple.simultaneous_individual_degree_raw` includes malformed original
  replies; `Tuple.simultaneous_individual_degree_balanced_raw` verifies the
  original single balanced wire label, preserves the full sampled direction,
  and gives support on actual individual-degree polynomials.
  `Tuple.DimensionWitness.necessity_of_dimension` uses the
  literal nine-branch test. Both have separate proof/correspondence and
  axiom files.
- **Reed–Solomon tensor-code corollary.**
  `Grid.reed_solomon_tensor_test` proves the five comparisons on the
  original finite strategy from the literal three-branch rejection, using
  the CMS bound and dyadic recursion. See `GridReedSolomon.md`.

- **Non-hyperlinear and non-sofic solution group.**
  `NonhyperlinearCorollary.pinned_nonhyperlinear_nonsofic` preserves
  the exact pinned game and its 0.914 gap, shows commuting value one with
  an attained strategy, and rules out separating the nontrivial mark in
  any unitary metric ultraproduct. The permutation bridge rules out a
  Hamming ultraproduct embedding as well.
- **One oracle query.**
  `OracleCorollary.one_query_sharp_absolute` and `one_query_sharp_with_R`
  verify the exact rejection bound and perfect completeness using the
  sharp line constant and the original density.

- **CVY bit reading.**
  The concrete sampler has exact perfect completeness, same-state
  projective bit soundness, and logarithmic/poly resource bounds. All
  four components pass strict pinned builds and their separate audits.

- **CVY full stability:** `CVYFullManuscript.binary_stable_presentations`
  passes the pinned 11,017-job native build. It gives the exact
  coefficient-one inequality for arbitrary unitaries in their original
  finite dimension, with polynomial-size logarithmic-length presentations,
  positive full-support weights, and named generator images in the actual
  binary group. See `CVYFullManuscript.md`.

- **Affine subspaces, diagonal lines, and one-bit answers.**
  `AffineSpaces.flat_sharp_absolute` gives all three bounds with the literal
  sharp K. `DiagonalSampling.diagonal_sharp_absolute` gives all five
  bounds with the exact min(1,(72+252K)mδ); the shorter consistency path
  strengthens it to min(1,(36+72K)mδ) on the same state and spaces.
  `DiagonalLower.hard_mixture_randomized` verifies the lower bound even with
  a branch-informed randomized codeword. `SharpOneBitAnswers.sharp_line_soundness_absolute`
  gives the separate constants 12K+9, 4K, and 4K for every independent sign
  law with separation at least 1/2. The new upper endpoints passed strict
  Lean and their separate axiom audits.

- **Adjustable soundness.**
  `AdjustableNativeEndpoint.exists_pinned_paired_output` proves that every
  fixed target strictly above the exact root threshold has a total computable
  emitter with attained perfect completeness, unrestricted entangled value
  at most the target on nonhalting instances, and exact sharp same-state
  recovery with the branch-weight ratio. See `AdjustableNativeEndpoint.md`.

- **Introductory strategy checks and exact fixed numerical bound.**
  `RandomRoles.random_roles` verifies the shared-bit role-swap example.
  `RationalVerifierCode.exists_repairScore_ge_five_sixths` gives the classical
  floor on the original rational verifier, and `uniformSampler_game` gives
  exact row duplication. `TwoBitTernaryGame` preserves the entangled value
  when Alice is restricted to two-bit replies encoding satisfying rows.
  `ExactComparisonGap.fixed_wire_value_le_exact` gives the actual
  0.9139325 no-case bound on the pinned fixed-weight wire, and
  `ComparisonAdjustableGap.threshold_decimal` checks the exact root interval.

## Still being closed

- The final polynomial **machine-time** claim for the composed answer
  reduction is separate from proved counted coefficient/copy costs and
  exact sampled rejection. The supplied-register verifier now has a
  native polynomial time theorem and equality to the manuscript acceptance
  on every packet pair, checking both factored identity words and all eight
  reply comparisons. The native seeded verifier now parses the exact uniform
  tape and lowers a guarded raw circuit using the explicit deterministic
  source-program hypothesis. The exact native fair-coin question law,
  same-state soundness, perfect-play preservation and Schmidt-rank bound
  now pass the combined 11,325-job pinned build. A separate pinned C103
  replay instantiates the source-program and accepting-pair hypotheses
  with the original MIPRE padded Cook–Levin describer and computes the
  composed verifier in native binary polynomial time. The subsequent
  isolated `TupleNativeMIPRELogProtocol` replay replaces only the
  stronger binary-digit premise with the manuscript's exact
  `2 * Nat.clog 2 n ≤ T`, preserving the source's timeout and answer
  domain. `TupleNativeMIPRELogBudget` bounds its actual serialized
  header, questions, and gate cap by a fixed polynomial in the
  manuscript's public size. The original question-sampler premise
  stays explicit. The two checks use standard axioms only. See
  `TupleNativeQuestionProtocol.md` and the C103 and C107 replay maps.
  `Tuple.native_raw_answer_reduction_soundness` and
  `Tuple.native_raw_answer_reduction_rank` handle arbitrary finite
  raw reply alphabets for the literal native acceptance by merging
  local outcomes on the original density and spaces. Five focused
  axiom queries pass with only the standard axioms.
- `hard:projection`, `hard:xor` and `hard:bell`: the native
  `ProjectionPCPManuscriptHardness` target passes 12,047 jobs. Its
  `exactEmitter` closes the full uniform CNF-to-ticket compiler,
  including exact visible names, local payloads, and hidden-coin
  multiplicities. The actual indexed projection reduction has
  logarithmic question labels; the normalized rational XOR and
  Bell reductions and the four approximation thresholds no longer
  take an exact-emitter premise. See `ProjectionPCPShortAnswerHardness.md`.
  Whole-manuscript clean replay remains separate.

## Checked alternate models and remaining adapters

- §6: `WeightedInvariant.weighted_expanding_partition` passes the native
  build and focused 19-endpoint audit for the actual arbitrary-weight
  quotient, with the prescribed bounded-algebra spectral gap, κ/64
  expansion, exact algebra equality, relative boundaries, and scalarity
  of the actual restricted walk. The lemma at manuscript lines
  1296–1318 does not assert weak-operator closure of an ambient
  representation; the prose proof's generation by projections is
  replaced by the direct block-mean argument.
- §7: the actual tracial quotient correction is native and audited.
  `ProbabilityBLRManuscript.correction_and_separation` also passes the
  pinned 10,013-job build and a 20-endpoint audit for arbitrary spatial
  ergodic probability-preserving actions and prescribed transports.
  The non-spatial orbit-factor paragraph also passes the focused
  10,047-job pinned build and a 19-endpoint standard-only audit.
  `ProbabilityBLRAbstractSeparation.correction_and_separation` uses the invariant
  Kolmogorov orbit law from finite Boolean marginals, extends the cylinder
  map by Hamming completion, transfers ergodicity, and pulls back the
  exact correction and both two-codeword separation estimates. An
  explicit instantiation from actual projections of a commutative
  von Neumann algebra is now checked in strict pinned Lean:
  `ProbabilityBLRAmbientCorrection.correction_and_separation` uses
  normality directly to give Hamming completeness. The companion sign
  equivalence preserves multiplication, the action, and the trace
  distance. All nine focused axiom checks are standard-only.
  Continuous shared-seed measurable selection is excluded from this review.

See `WeightedInvariantManuscript.md` for the closed weighted
partition theorem and its precise abstract model, and
`WeightedPartitionManuscript.md` for the individual estimates.

The global reproducible audit is separate from the compiled proofs and
checks declarations by original source-module ownership.
