# December 17 manuscript: theorem correspondence

This is a **statement-by-statement fidelity audit**, not a claim that every
proof in the manuscript has an unconditional Lean endpoint. It checks the 40
environments named `theorem`, `lemma`, `corollary`, or `proposition` in
`revision-dec17/main.tex`; line numbers refer to that file. Equation labels
inside statements and unlabeled proof paragraphs are not additional entries.
The source SHA-256 is `74d3cf63f543bc41e4b5824971710458b6ecfc361f780853abf9ec11d64f260c`. The baseline is pinned Lean 4.36.0 and the pinned Lake manifest. Source
existence, formal statement fidelity, successful replay and final release
scope are different things.

**Status key.** **Checked** identifies a corresponding endpoint or named
stack of checked statements. **Route checked** means the required specialized
use or substantial components are checked, but the full literal standalone
prose formulation was not located. **In progress** retains the exact missing
verification obligation; a conditional theorem or a source draft is not an
unconditional result. Continuous shared-seed measurable selection was
explicitly excluded; finite seeds are included where the endpoints say so.

Names below are relative to `Papers.LowTotalDegree` unless the Vidick port
is named. Short BCS names in the same cell omit the repeated BCSHalting prefix; when a module and namespace share their basename, “corresponding file” means that basename. Paths in the Lean column are under
`formal/Papers/LowTotalDegree/` for the actual source files.

## Main theorems and low-degree estimates

| Manuscript label (line) | Actual Lean declarations and source | Correspondence and boundaries |
| --- | --- | --- |
| `thm:line` (75) | `BCSHalting.sharp_line_absolute`, `sharp_line_absolute_seeded` — `BCSHalting/SharpLine.lean` | **Checked.** Takes `C = 3200` and `K = K_100`; same original mixed density, original local spaces, projective polynomial decoders and all three comparisons, including whole-line inequality. `sharp_line_with_R` is the classical-input version. The older `RevisedTensor.theorem11_absolute` uses a larger constant and is not the correspondence endpoint. |
| `thm:halt` (107) | `BCSHalting.Theorem2Sharp.exists_pinned_sharp_paired_output` — `BCSHalting/Theorem2Sharp.lean`; `VidickWirePromiseTheorem.wire_promise_re_complete` — `vidick-value-port/VidickWirePromiseTheorem.lean`. | **Checked.** Literal positive rational three-distinct-variable rows and uniform slot, fixed universal machine and computable specialization to a program/input pair. Attained perfect finite-dimensional strategy, unrestricted value at most .914, and paired exact `52,000 B` same-state projective decoder for the literal repeated base game. The nonconstructive uniform precision is fixed once; no numerical precision or polynomial runtime is asserted. The RE port pads/relabels the same wire, with disjoint tags eliminating the synchrony branch on support. |
| `thm:blocks` (138) | `BCSHalting.sharp_block` — `BCSHalting/SharpBlock.lean` | **Checked.** Actual block law, legal local answers and classical hypothesis, with `K_R = 256(1+(1+R)·2^122)`. Projective codeword outputs on the original spaces and three original-law comparisons. |
| `ldt:lem:gram` (378) | `Comparison.gram_lemma_triangle`, `gram_lemma_self`, `gram_lemma_commutator` — `Comparison.lean` | **Checked.** Three inequalities/identity on the same matrix space; intermediate scalar Gram estimates are separate. The transposed right-factor convention is part of the disagreement representation. |
| `ldt:lem:pgm` (388) | `PGM.pgm_lemma` — `PGM.lean` | **Checked.** PSD ensemble and arbitrary completed PGM, query-dependent grouping, exact factors `2u` and `2u/Δ`. No division by the weight of a zero-label state is required. |
| `ldt:lem:weighted` (442) | `BCSHalting.sharp_one_vector_faithful` — `BCSHalting/SharpOneVector.lean`; `sharp_one_vector` — `BCSHalting/SharpSupport.lean` | **Checked.** Faithful support first, then support compression; the singular case is not assumed invertible. The `2^(-96) tr(X²)` threshold and strict `1/8` target concern a unit vector in the original support. |
| `ldt:th:ensemble` (466) | `BCSHalting.sharp_ensemble_optima`, `sharp_simultaneous_prediction` — `BCSHalting/SharpEnsembleBound.lean`; `BCSHalting.sharp_rank_one_prediction` — `BCSHalting/RankOneTableOptimum.lean` | **Checked.** Both exact optimum bounds, with the retained-trace ensemble at `2^121` times the vector defect and the second comparison at `2^122`. Outcomes of the table ensemble are refined to unit directions by the finite spectral construction; no global code/classical hypothesis enters. |
| `ldt:th:table` (638) | `BCSHalting.sharp_density_table`, `sharp_density_table_legal` — `BCSHalting/SharpBlock.lean` | **Checked.** Bob's original-factor table POVM at `2^122 δ`; the legal adapter retains original answer probabilities via grouping. The table at this stage is not assumed to be a codeword. |
| `ldt:lem:round` (649) | `Round.round_isometry` — `Round.lean` | **Checked.** Isometries remain in the same dilation space, giving the weighted square-error estimate with factor 2 and projective measurements on the input space. |
| `ldt:cor:R` (682) | `SharpClassicalDependence.Ropt_mem`, `Kopt_mem`, `optimal_constants_comparison` — `SharpClassicalDependence.lean` (`Ropt_mem`) and `SharpQuantumOptimum.lean`; `ClassicalPairSharpness.arbitrarilyLarge` — `ClassicalPairSharpness.lean` | **Checked.** Attained optimal constants, `max(1,R_*)` convention in the upper bound, and actual marked-pair examples with unbounded `R_*`. The lower inequality uses deterministic strategies as quantum strategies. |
| `ldt:cor:bit` (1013) | `SharpOneBitAnswers.sharp_line_soundness_absolute` — `SharpOneBitAnswers.lean` | **Checked.** Every independent finite sign law separating distinct symbols with probability at least (1/2), no sign advice to intermediate symbol measurement, and separate `(12K+9)δ`, `4Kδ`, and `4Kδ` original-state bounds. The finite sign-function alphabet already represents arbitrary laws on it. |
| `ldt:cor:subspace` (1047) | `AffineSpaces.flat_sharp_absolute`, `flat_sharp_with_R` — `BCSHalting/SharpFurtherTests.lean` | **Checked.** Uniform affine flat and a uniform point in it, same sharp line constant, all three bounds on the original state and factors. |
| `ldt:cor:diag` (1073) | `DiagonalSampling.diagonal_sharp_absolute`, `diagonal_improved_absolute` — `BCSHalting/SharpFurtherTests.lean`; `DiagonalLower.hard_mixture_randomized` — `DiagonalHardStrategy.lean` | **Checked.** All five same-state experiments under the literal diagonal law, capped by `min(1,(72+252K)mδ)`; strengthened bound is separate. Lower bound permits a branch-informed randomized classical codeword, not only a single fixed output. |

## Algebraic reduction and three-variable verifier

| Manuscript label (line) | Actual Lean declarations and source | Correspondence and boundaries |
| --- | --- | --- |
| `lem:ring` (1123) | `BCSHalting.TableauPeriodicAlgebra.halts_iff_finite_four_relator_model` — `BCSHalting/TableauPeriodicAlgebra.lean`; `FourRelatorCompiler.doubly_periodic_iff_finite_four_relator_model`; `PrecisionMachineComputability.machinePrograms_rec` — corresponding BCS modules. | **Checked chain.** Fixed free binary algebra over `F₂` on three generators, actual four relations and nonzero corner witness. Tableaux/Wang compilation is checked, rather than requiring the paper's external periodic tiling result as an axiom. Primitive recursive codes witness the syntactic construction; the quotient/finite-image assertion is an equivalence. |
| `lem:struct` (1199) | `BCSHalting.ManuscriptStructureSemidirect.full_factor_unique`, `full_word_problem`; `ManuscriptStructureSemidirectAction.factorsToFull_mul`; `ManuscriptStructurePropertyT.h_kazhdan`, `full_kazhdan`; `ManuscriptStructureParabolicGeometry.outside_alphabet_generates`; `ManuscriptStructureParabolicKazhdan.transported_kazhdan`; `ManuscriptStructureParabolicWords.arbitrary_span_structure`; `ElementaryParabolicNormalizer.transported_outside_eq` — corresponding BCS files. | **Checked.** Exact semidirect action and unique factorization, full finite alphabet and word problem, effective property-(T) lower constants, and transported finite alphabet, primitive-recursive word problem, and effective Kazhdan constant for every binary subspace with the stated complementary dimension. Conjugator independence is separate and exact. |
| `lem:sos` (1239) | `BCSHalting.AbstractSOSKazhdan.effectiveCommutator_of_propertyT` — `AbstractSOSPropertyT.lean`; `AbstractSOSComputable.compile_computable`; `GroupAlgebraSOSCertificate.candidate_isSOS_of_kazhdan_projection`; `MatrixSOSCompilerComputable.compile_computable` — corresponding BCS files. | **Checked.** Arbitrary finitely generated discrete property-(T) group with a computable identity test, a common natural constant, and a computable output of true relators and positive rational tolerance for each word and positive rational error. The certified rational search replaces the manuscript’s real-closed-field implementation. The actual matrix-word specialization remains checked separately. |
| `thm:group` (1267) | `BCSHalting.MarkedPresentationEndpoint.exists_universal_group_reduction` — `BCSHalting/MarkedPresentationEndpoint.lean` | **Checked.** Total computable presentation, mark and positive rational tolerance, finite PresentedGroup quotient in the yes case, and strict normalized tracial obstruction at (1/2) in the no case. Uses computable paired input to a fixed universal machine. |
| `prop:uniform` (1273) | `BCSHalting.PrecisionFixedVerifier.UniformCutoff`; `PrecisionUniformFromRankModel.uniform_cutoff`; `PrecisionCoordinateReconstruction.uniform_cutoff_of_coordinate_reconstruction`; `ALTFiniteReconstruction.coordinate_reconstruction`; actual discharge in `MarkedPresentationEndpoint.lean` and the Theorem 2 chain. | **Checked composition.** The intermediate first two cutoff theorems still explicitly take reconstruction and the numerical rank assumption; the actual endpoints discharge them. Quantifier order is one (k_0), then *all* sufficiently large (k) and *all* inputs (u); no computed numerical cutoff. |
| `lem:partition` (1296) | `BCSHalting.WeightedInvariant.weighted_expanding_partition` — `BCSHalting/WeightedPartitionManuscriptFinal.lean`; `selected_held_fixed_scalar` and `invariantAlgebra_eq_blockAlgebra` in its dependencies. | **Checked in the actual bounded trace quotient.** Arbitrary positive atom weights, lazy reversible quotient walk, exact bounded star algebra equality, `κ/64` expansion, exceptional mass and total boundary, weighted mean relative boundary, and scalarity of the actual held selected walk. Gap/projection is on the closed fixed Hilbert space. An additional ambient weak-operator representation is not a conclusion of this partition lemma. |
| `lem:component` (1415) | `BCSHalting.PrecisionStandaloneComponentExistence.exists_component`, `PrecisionStandaloneComponent.data_of_selected`; `PrecisionSelectedComplexCenter.full_center_constant_ergodic`, `full_center_column_transfer`; `PrecisionSelectedSignBundle.selected_sign_data`; `PrecisionSelectedComponentRead.root_any_coefficients`. | **Checked.** A data-returning construction from the actual countersequence, without the downstream contradiction. One masked corner supplies the full complex internal center, exact replay on any germ representative, all four kills, constant ergodicity, every-element first-column transfer and full binary covariance for the original selected signs with the marked detector. See [scope and replay](StandaloneComponentScope.md) and the [interface map](LemComponentInterface.md). |
| `lem:blr` (1541) | `BCSHalting.ProbabilityBLRManuscript.correction_and_separation`; `ProbabilityBLRAbstractSeparation.correction_and_separation`; `ProbabilityBLRAmbientCorrection.correction_and_separation` — corresponding files; `TracialBLRArbitraryCode.correction_actual` for the selected quotient use. | **Checked.** Spatial action uses the prescribed transports and ergodicity. The separate abstract orbit-law factor extension also proves correction and pairwise separation with the exact (10^{-4}), (1/100) and `3ρ` thresholds for large absolute rank. The concrete commutative von Neumann adapter derives Hamming completeness from countable joins and trace normality, with a checked sign equivalence. This is not continuous shared strategy-seed selection. |
| `lem:module` (1682) | `BCSHalting.CorrectedCodeRootAction.representation`, `representation_evaluate`, `representation_kill`, `representation_detect`; `CorrectedCodeMatrixAction.matrix_representation_evaluate`; `TracialCorrectedCode.tracialRepresentation`, `tracialRepresentation_kill`, `tracialRepresentation_detect`. | **Checked algebraic route.** Exact unital ring homomorphism given by the root action on transported codeword, with the kill/detect consequences under the actual selected-center hypotheses. The lemmas expose those hypotheses; finite transfer and production from a countersequence are separate. A downstream contradiction is not a stronger assertion of the standalone geometric hypotheses. |
| `lem:compile` (1763) | `BCSHalting.MatrixMachineGap.machineGap`, `machineGap_pos`, `machineGap_le_one`, `base_value_le_one_sub_machine_gap`, `halts_solution_representation` — corresponding file; `HaltingCompiledGapOrdered.value_le_one_sub_computedGap` and `PrecisionComputableVerifierEndpoint.exactEmitter` in the actual chain. | **Route checked.** Computable rational gap, exact solution representation with (J=-I), and unrestricted no-case bound for the emitted system. Six-row Slofstra simulation and finite witness are checked. The production endpoint is written on the actual matrix-machine presentation/layout plus its obstruction; it should not be described as an API taking arbitrary unrelated presented-group encodings without the explicit hypotheses. |
| `lem:puncture` (1950) | `BCSHalting.RecoveryPuncturedDesign.classical_hyp` — `BCSHalting/RecoveryPuncturedDesign.lean`; `RecoveryPuncturedFourier.full_space_classical`; `BCSHalting.RecoveryPuncturedDesign.punctured_block_decode` — `BCSHalting/RecoveryPuncturedDecode.lean`. | **Checked.** Ordered distinct nonzero pairs give exactly the punctured even triples; binary linear code (R=3); full-space Fourier proof and degenerate-pair handling are explicit. Size hypothesis `2 < card(I → F)` specializes to binary dimension at least 2. |
| `lem:decode` (1962) | `BCSHalting.AdjustableSharpRecovery.recover_old_of_lines`, `projective_recovery` — `BCSHalting/AdjustableSharpRecovery.lean`; `RecoverySharpConstant.wordLocal_from_punctured`, `recover_serialized_repetition` — `BCSHalting/RecoverySharpConstant.lean`. | **Checked chain.** Local projective affine pair/trace prediction constant `B = 2(12K+9)K_3` on same spaces and state. `recover_old_of_lines` gives `1040 B` against the old (1/8,1/8,3/4) loss, with per-line witnesses supplied by the checked line decoder; the unconditional adjustable endpoint uses ratio `max(1/(4α),3/(4(1−α)))`, equal to 1 at `α = 1/4`. Final released fixed wire is reweighted and has `52,000 B`, not `1040 B` against that reweighted loss. |
| `lem:sharp` (2018) | `BCSHalting.ConcreteComparisonVerifier.legal_comparison_bounds` — `BCSHalting/ConcreteComparisonSoundness.lean`; `ThreeVariableVerifierCore.exists_legal_projective` and exact dilation/sampler bridge. | **Checked chain.** Both displayed inequalities with exact coefficients and `u = 2·comparisonScore − 1`. The named inequality takes legal projective replies; common dilation/legalization transfers the unrestricted strategy case without exposing hidden slot or masks. Separate fixed-wire theorem yields .9139325, with .914 kept in the main statement. |

## Corollaries, answer reduction and hardness

| Manuscript label (line) | Actual Lean declarations and source | Correspondence and boundaries |
| --- | --- | --- |
| `cor:nonhyperlinear` (2202) | `BCSHalting.NonhyperlinearCorollary.pinned_nonhyperlinear_nonsofic` — `BCSHalting/NonhyperlinearCorollary.lean`; `NonhyperlinearPresentationFacts.finite_presentation_data`, `marked_commutes`. | **Checked.** Actual pinned self-code output, unrestricted .914, attained perfect commuting play, central nontrivial (J), and any unitary metric ultraproduct map kills it. Hamming-to-unitary permutation bridge yields nonsoficity. |
| `cor:marked` (2217) | `BCSHalting.MarkedPromiseCompleteness.marked_promise_re_complete` — corresponding file. | **Checked.** Computable many-one reduction and uniform semidecision by finite permutation certificates; exact separated no-case, not a total decision outside the promise. |
| `cor:lists` (2226) | `RestrictedBlockLists.restricted_list_values`, `restricted_attained_perfection` — `RestrictedBlockLists.lean`. | **Checked.** Exact sandwich with `θ/K_R`, allowed-list support, and actual deterministic attainment at perfect value. No assumption of an attained entangled optimum. |
| `cor:one` (2236) | `OracleCorollary.one_query_sharp_absolute`, `one_query_sharp_with_R` — `OracleCorollarySharp.lean`; `replay_eq_conditional_born`, `one_query_perfect` in the base file. | **Checked.** Same Bob point POVM in both branches, exactly uniform marginal, finite causal verifier/instrument, final-decision-only oracle response. Sharp `α/[2(1+8K)]` and honest perfect completeness. |
| `comp:tuple` (2406) | `Tuple.simultaneous_total_degree`, `simultaneous_total_degree_seeded` — `TupleBlock.lean`. | **Checked.** All tuple coordinates compared jointly, with `K_6R` independent of tuple size and the original same-line law. The classical bound parameter is explicit; it is not a sum of (k) decoders. |
| `comp:simultaneous` (2458) | `Tuple.simultaneous_individual_degree_balanced_raw` — `TupleIndividualLabelLaw.lean`; `simultaneous_individual_degree_raw` — `TupleIndividualMalformed.lean`; `Tuple.DimensionWitness.necessity_of_dimension` — `TupleDimensionWitness.lean`. | **Checked.** Exact `q ≥ 2md+1` and classical bound at (md), one balanced visible label of the actual nine-branch test and the full raw sampled direction, malformed-answer treatment, original-state projective tuples in the individual-degree code. Three errors with exact `(756K_6R+252)mδ`. Unlabeled dimension-necessity example also checked. |
| `comp:answer` (2602) | `Tuple.native_answer_reduction_soundness`, `native_answer_reduction_completeness`, `native_answer_reduction_rank` — `TupleNativeAnswerSoundness.lean`, `TupleNativeAnswerCompleteness.lean`, `TupleNativeAnswerRank.lean`; `Tuple.nativeAnswerProtocol_polytime` and `nativeAnswerProtocol_uniform` — `TupleNativeAnswerProtocol.lean`; `Tuple.native_raw_answer_reduction_soundness`, `native_raw_answer_reduction_rank` — `TupleNativeRawAnswerSoundness.lean`. | **Checked.** Same-state loss constant `950+5200K_6R`, consistent/commuting perfect transfer, exact finite fair-coin law and Schmidt-rank comparison are checked. Earlier native C103 instantiation of the padded describer has explicit original sampler/codecs and Valid-input hypothesis. The strict C107 replay proves the literal `2 ⌈log₂ n⌉ ≤ T` endpoint and bit-size budgets via `nativeMIPREPaddedProtocol_instantiates_logValid` (`TupleNativeMIPRELogProtocol.lean`) and `nativeMIPREPaddedPacket_size_manuscript` (`TupleNativeMIPRELogBudget.lean`). Soundness and rank also cover arbitrary finite raw-reply alphabets via the separate raw readout adapter. Polynomial time in actual malformed packet length is not a polynomial bound in public (B) on arbitrarily long malformed strings; the manuscript's legal finite answer size is a separate bounded claim. |
| `hard:projection` (2835) | `ProjectionPCPManuscriptHardness.exactEmitter`, `projection_npHard`, `indexed_projection_npHard`, `indexed_projection_reduction` — `ProjectionPCPManuscriptHardness.lean`; `ProjectionPCPIndexedWireIso.exactSupportIso`; `ProjectionPCPShortChosenGame.chosen_perfect`, `ProjectionPCPShortChosenGap.chosen_gap`. | **Native endpoint checked.** The actual CNF emits the exact two-bit/one-bit rational projection game in polynomial time, with the attained classical perfect strategy and an absolute entangled gap. The very indexed reduction witnessing hardness has polynomial support and logarithmic question length on each role; relabeling preserves positive-support game values. |
| `hard:xor` (3070) | `ProjectionPCPManuscriptHardness.exactEmitter`, `xor_npHard` — `ProjectionPCPManuscriptHardness.lean`; `ProjectionPCPCompactXOR.folded_compact_promise`; `ProjectionPCPCompactXORRational.actual_rationality`; `ProjectionPCPFoldNativeBounds.native_folded_bounds`. | **Native endpoint checked.** Actual polynomial-time emitted three-player XOR game, with exact rational signed normalization, folding and cancellation. For the stated positive adjustable thresholds it proves NP-hardness with no exact-emitter premise. |
| `hard:bell` (3141) | `ProjectionPCPManuscriptHardness.bell_npHard`, `xor_additive`, `xor_one_sided`, `bell_additive`, `bell_two_sided` — `ProjectionPCPManuscriptHardness.lean`; `ProjectionPCPCompactBell.folded_compact_values`; `ProjectionPCPCompactThresholds.cutoff_on_compact`. | **Native endpoints checked.** Exact rational ℓ₁-normalized Bell functional and affine relation to XOR value; the emitted CNF reduction proves the requested hardness and all four additive/multiplicative approximation regimes without an emitter premise. |

## Tensor-code transfer and CVY stability

| Manuscript label (line) | Actual Lean declarations and source | Correspondence and boundaries |
| --- | --- | --- |
| `grid:transfer` (3187) | `Grid.grid_table_mixed` — `GridStrategyMixed.lean`; `Grid.grid_transfer` — `GridTransfer.lean`; `Grid.grid_density_unit`, `grid_density_loss` — `GridDensityLaw.lean`. | **Checked.** Exact axis and hidden-slot independent-pair experiments, `2^130 (mδ_a+δ_p)` table bound separately from code decoding. Actual robustness coefficient (R_m) is a hypothesis exactly for choosing a codeword (and the decoded code is nonempty there); original-factor projectors with the displayed common constant. The finite coefficient family (Z) represents the original mixed density with the transpose convention. |
| `grid:rs` (3419) | `Grid.reed_solomon_tensor_test` — `GridReedSolomonVerifier.lean`; `Grid.grid_rs_robust_uniform` — `GridRSUniform.lean`; `GridSubcubeExact` on the exact law. | **Checked.** Actual Reed–Solomon evaluation subsets, explicit `R_m ≤ 32m^8`, actual JNVWY three branches with independent hidden-slot pair and reversed roles, five comparisons with the same pair of projectors. Explicit `2^155 m^9 δ` bound. |
| `cvy:full` (3483) | `BCSHalting.CVYFullManuscript.binary_stable_presentations` — `BCSHalting/CVYFullManuscript.lean`. | **Checked.** Actual presented group and distinct nonzero named generator images, positive full-support relator law independent of matrix input, polynomial size and logarithmic relator length, exact coefficient 1 in the original dimension. Library 120-regular expander replaces the paper's auxiliary permutations; finite spectral-threshold law and terminal finite maximum replace analytic choices. Nonuniform existence, not a polynomial presentation compiler. |
| `cvy:bits` (3510) | `BCSHalting.CVY.concreteBit_perfect`, `concreteBitAlice`, `concreteBitBob` — `BCSHalting/CVYBitPerfect.lean`; `concreteBitSoundness` — `CVYBitConcreteSoundness.lean`; `concreteBit_cardinality_polynomial`, `cvyAlice_answerBits_le` — `CVYBitResources.lean` (same CVY bit namespace). | **Checked.** Honest answer maps are literally binary-linear; Bob's designated bits are projections. Exact supported sampler, polynomial question/test count, `O(log(k+1))` Alice dimension, same-state projective Alice outcome and uniform designated-bit mean against Bob's original measurements. |

## Release caveats and additional scope findings

1. **Separate endpoint and release-wide checks.** All three hardness rows
   now route through the exact native source emitter; the 12,047-job
   native endpoint build, the focused standard-axiom results, and the
   native hardness dependency audit support those exports. A full clean
   release build is a separate check. The §7 concrete von Neumann
   adapter and sign-distance bridge are checked separately in
   `ProbabilityBLRAmbient.md`. The §6 bounded-quotient partition
   does not claim an additional concrete weak-operator realization.
2. **Standalone prose breadth beyond Theorem 2.** Sections 5–7 are used
   in a checked fixed-matrix construction. The broad standalone
   `lem:struct` and `lem:sos` have their own checked general interfaces.
   The exact all-coordinate `lem:component` export is now checked
   separately from the contradiction. See its scope and interface map. `lem:module` is an exact algebraic
   construction under its selected-center hypotheses and should be
   described with those inputs.
3. **Distinguish checked value theorems from compiler resource claims.**
   The fixed universal-machine cutoff is a classical existence proof;
   it is neither a numerical bound nor a polynomial runtime result.
   Likewise mathematical finite support, counted local costs, and an
   actual native worst-case time certificate are different assertions.
4. **Intentional non-scope.** Continuous shared-randomness measurable
   selection was excluded. Do not report it as a remaining requirement.
   The non-spatial probability-algebra orbit-factor argument for BLR and
   the finite threshold law in CVY address different questions.
5. **No extra unconditional downstream gap was identified** by this
   source comparison. The statement audit does not substitute for
   rebuilding and checking dependencies and axioms.

## Evidence locations

- Main results: `formal/Verification/MainBodyScope.md`,
  `MainBodyFidelity.md`, `Theorem2.md`, `Theorem2SharpAxioms.lean`,
  `AdjustableNativeEndpoint.md`, and the Vidick port's `PORT.md`.
- Algebra extraction: `PrecisionCoordinateReconstruction.md`,
  `PrecisionSelectedRankContradiction.md`, `WeightedInvariantManuscript.md`,
  `WeightedPartitionAxioms.lean`, `BCSEJKazhdanAxioms.lean`,
  `BCSMatrixSOSEffectiveAxioms.lean`, `ProbabilityBLRAbstractAxioms.lean`.
- Tuple/resource route: `TupleIndividualLabelLawAxioms.lean`,
  `TupleNativeQuestionProtocol.md`, `BCSTupleComposedBinaryAxioms.lean`,
  and the staged `drafts/c107-answer-log/README.md`. Older point-in-time
  `TupleAppendix.md` gives useful names but its open-status paragraph
  predates the actual individual-degree endpoint.
- Hardness: `ProjectionPCPExplicitScope.md`,
  `ProjectionPCPIndexedHardnessAxioms.lean`,
  `ProjectionPCPFinalNativeFoldAxioms.lean`, and the explicit source
  hypotheses of the conditional public endpoints.
- Final appendix: `GridReedSolomon.md`, `BCSGridReedSolomonAxioms.lean`,
  `CVYFullManuscript.md`, `CVYFullManuscriptAudit.lean`, and
  `BCSCVYBit{Perfect,Soundness,Resources}Axioms.lean`. The earlier
  `GridAppendixStatus.md` classical-open paragraph predates the closed
  Reed–Solomon result.

Additional C109 evidence: `structure-general-c109-axioms.log`, `abstract-sos-propertyT-c109-axioms.log`, and the focused native replay logs.

The final native hardness evidence includes `projection-pcp-final-c109b-native.log`, `projection-pcp-final-c109-axioms.log`, and `projection-pcp-final-c109-dependencies.log`.
