# December 28 revised Halting–LCS verification

**Status:** all 42 revised target modules passed the final pinned canonical build, including the general RE upper inclusions for both trace and Hamming promises. All 94 independent named endpoint axiom checks passed.

## Scope and pinned sources

The revised Halting–LCS manuscript has SHA-256
`ce931b19cfffe947357885beb2883dc3b981b2d1fb971c0a3f059ae55d410f0d`.
The LIN-MIP standalone2 manuscript has SHA-256
`7370c2cac43c6237f0d7418b8d525025295f8ac03ac376bcec79e6520dec2a2d`.
The checked code uses Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and the pinned Lake manifest.
The repository baseline before the December 28 updates is
`2ad11ba15e6e9008250746b20f9417140a547566`.
No previous source file is replaced by the new quadratic proof.

## Main theorem (checked)

The executable compiler is
`HaltingLCS.NativeRevisionQuadraticFinal.fixedCompiler`. Its proof is not
an assertion of the older compiler's correctness: it enumerates the
new quadratic palette, relators and degree-four coefficient products;
constructs the exact concrete root models and the exact serialized
weighted occurrence law; proves the uniform nonhalting mean-defect
separation and finite halting model on this law; and transports both
through the common local gadget compiler and parallel repetition.

| Result | Checked Lean declaration |
|---|---|
| Halting-LCS Theorem 1: one uniform threshold, every larger fixed count, polynomial runtime, perfect yes-case, 0.9134 no-case | `HaltingLCS.NativeRevisionQuadraticFinal.theorem_1_revised` |
| LIN-MIP main bound 0.9135 on the **same** compiler | `HaltingLCS.NativeRevisionQuadraticFinal.linmip_halting` |
| Polynomial weighted presentation, short relators, positive single-generator marker, normalized full-support rational law, finite quotient and uniform arbitrary-dimensional mean defect | `HaltingLCS.NativeRevisionQuadraticFinal.weighted_presentation_revised` |
| Exact final occurrence count | `HaltingLCS.NativeRevisionQuadraticFinal.exact_output_count` |
| Perfect completeness for every repetition count | `HaltingLCS.NativeRevisionQuadraticFinal.all_counts_completeness` |
| Exact concrete runtime evidence | `HaltingLCS.NativeQuadraticEndToEndEvidence.evidence` |
| Exact serialized compiler output identity | `HaltingLCS.NativeQuadraticEndToEndEvidence.outputExact` |
| Uniform quadratic separation | `HaltingLCS.NativeQuadraticAnalytic.uniform_quadratic_separation` |

The canonical core build completed with exit 0 on December 28, 2026,
using the pinned toolchain. The proof-route audit traversed 100,257
reachable kernel constants, with zero unresolved references. It verified
the presence of the actual new emitter, its exact evidence, the quadratic
uniform separation and selected-corner periodic reconstruction, finite
model, generic backend, and `QuantumParallelRepetition.distributionUniformExponential`.
It verified the absence of the old `theorem_1_1`, old full root
`runtimeEvidence`, and Vidick's `HaltingGameValue.HaltingReducesToGameValue`.
Every named main endpoint reports only
`propext`, `Classical.choice`, and `Quot.sound`.

## Correspondence and limitations

- The collaborator's four literature hypotheses are not extra axioms or
  parameters of the actual main theorem. We use previously checked
  sufficient exact instances of the required low-degree, internality,
  and repetition results, rather than claiming every stronger literature
  formulation has been formalized verbatim.
- The mathematical revised tracial decoding and predictable-vector results
  include the stated smaller-field ranges. The separate executable
  smaller-field selection, line enumeration, geometry and dense input
  locations are verified. The actual joined packet runtime in the main
  theorem uses the previously verified **larger** fields, a sufficient
  specialization satisfying the mathematical field hypotheses and the
  exact quadratic coefficient width. The entire smaller-field packet
  chain is not claimed to be integrated.
- Lean checks the precise formal statements. This manuscript mapping is
  a source correspondence report, not a formal theorem relating natural
  language or TeX to Lean. See the comparison and mathematical optimization
  records for details of the adapted proofs.

## Remaining revised corollaries and reproducibility

The initial full pinned build completed with exit 0 (15,480 Lake jobs); the follow-up adds the explicit general-input RE upper inclusions.
It checked the revised manuscript's remaining reduction and consequence
endpoints on the same actual quadratic output (or its stated polynomial
self-code/same-packet unamplified specialization). All following endpoints
were checked in the full canonical build.

| Manuscript topic | Lean declaration |
|---|---|
| Exact three-bit syntax, arbitrary recognizable binary language and explicit serialized transition tables | `NativeRevisionQuadraticFinal.syntax_pairs`, `recognizable_words`, `explicit_machine_tables` |
| Original-space tracial line-versus-point decoder (both field-size arms) | `Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial.polynomial_decoder` |
| Arbitrary-beta predictable vector, explicit table and maximum form | `Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVectorGeneral.predictable_table`, `predictable_vector_parameterized` |
| Weighted bit soundness | `Papers.LowTotalDegree.BCSHalting.CVY.Weighted.Revised.soundness` |
| Executable kernel field choice and revised honest completeness | `NativeRevisionTracialFieldSetup.Kernel.selected`, `setup_polytime`, `field_condition`; `Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel.honest_legal` |
| Revised smaller CVY field/line inventory and geometry | `NativeRevisionTracialFieldSetup.Bit.selected`, `modulus_polytime`; `NativeRevisionTracialLineInventory.lineList_exact`, `lineList_polytime`; `NativeRevisionTracialCVYInventory.geometry_polytime`; `NativeRevisionTracialCVYDenseLocations.nativeLocations_exact` |
| Unamplified constant-gap algorithm/weighted conversion | `NativeRevisionUnamplified.cor_algorithm`, `base_of_witness` |
| Arbitrary finite-dimensional reflection-defect operator theorem (actual same output, explicit tables) | `NativeRevisionOperator.quadratic_operator_correct`, `quadratic_operators_polytime`, `quadratic_operators_explicit_tables` |
| Binary wire decision RE-completeness | `NativeGridFeasibility.LiteralWire.quadratic_binary_wire_re_complete_poly` |
| Short-answer, logarithmic question length, polynomial verifier | `NativeRevisionQuadraticMIP.cor_mip_short_protocol` |
| Fixed-gap and ordinary MIP* = RE | `NativeAdaptiveTranscript.quadratic_mipStar_eq_RE`, `quadratic_oneRound_mipStar_eq_RE` |
| Marked finite-group length-three decision promise RE-completeness | `NativeRevisionGroupQuadratic.finite_marked_group_re_complete_three`, `marked_group_re_complete_three` |
| Signed-permutation completeness and arbitrary contraction trilinear trace gap | `NativeRevisionConsequencesActualTrace.actual_quadratic_trilinear` |
| Full trilinear trace promise RE-completeness on valid nonempty explicit input lists | `NativeRevisionTraceREComplete.trace_re_complete`, `recognize_re`, `recognize_yes`, `recognize_no`, `accepted_exact_trace` |
| No complete enumerable sound upper-trace certificates for all negative outputs | `NativeRevisionNoUpperCertificates.no_complete_trace_upper_certificates` |
| Marked permutation Hamming inequality | `NativeRevisionConsequencesActualHamming.actual_quadratic_hamming` |
| Full Hamming promise RE-completeness and whole-group failure fraction | `NativeRevisionHammingREComplete.hamming_re_complete`, `whole_group_failure` |
| Every-output perfect commuting strategy with finite-dimensional halting promise (LIN-MIP standalone) | `NativeRevisionConsequencesActualQC.actual_quadratic_every_output_commuting` |
| Eventual shared-state witness growth for any computable bound and sufficiently large output bit length | `NativeRevisionConsequencesActualGrowth.actual_quadratic_eventual_growth` |
| Eventual growth of original group order and marked permutation degree | `NativeRevisionGroupActualGrowth.actual_group_and_permutation_growth`, `actual_group_order_growth`, `actual_permutation_degree_growth` |
| Affine barrier/decidable feasibility | `NativeRevisionAffineBarrier.scalar_iff`, `decidable_feasibility`, `no_affine_reduction` |

Names not beginning with `Papers.` in this table are under the
`HaltingLCS.` namespace. The complete checked declaration list is in
the release endpoint-audit manifest. The trace and Hamming upper inclusions
apply to arbitrary valid explicit input rows, not just the image of the
compiler. Both use the primitive-recursive finite marked-group certificate
recognizer. For the trace soundness direction the central fixed-point-free
marker in a finite regular action is paired into a signed basis; the reverse
lift preserves exact products and the contraction norm. The Hamming upper
inclusion uses exact regular-action distances, including the whole-group
failure bound. The unnumbered fixed infinite-group, universal ultraproduct
and quadratic-form discussion is not asserted to be separately formalized.

The actual MIP* = RE proof-route audit traversed 101,292 kernel constants,
with zero unresolved references. The actual unrepeated short-protocol
audit traversed 95,652 constants, with zero unresolved references. Both
audits require the revised unamplified compiler construction and exact
quadratic evidence and reject the prior old-compiler correctness shortcut
and Vidick halting reduction. Fixed parallel repetition is used for the
standard 2/3 vs 1/2 MIP* gap; recursive compression is not used.

**Final release verification.** The initial all-target canonical build
completed with exit 0 (15,480 Lake jobs); its minimal configuration replay
also exited 0. The final combined minimal-configuration build, including
the three general promise-recognition/reverse-lift modules, completed
with exit 0 (15,485 Lake jobs). Independent Lean processes imported all
42 actual target modules separately, with warnings-as-errors for the
axiom queries, and verified all 94 named checks: 91 report exactly the three
standard axioms, and 3 report only `propext` and `Quot.sound`.
A lexical scan of all 229 new Lean source files found no explicit
`sorry`, `admit`, `sorryAx`, or new axiom declarations.
The endpoint audit and source checksum manifest accompany this report.
Some source files emit cosmetic linter warnings in the canonical build;
none are proof gaps or nonstandard axioms. This is a pinned canonical
incremental build and separate endpoint-import axiom audit, not a claim
that every imported dependency has been independently rechecked by a second
kernel.

Reproduce with `REVISED_REPLAY.md`. Compare versions in
`REVISION_COMPARISON.md`, and see `OPTIMIZATION_LOG.md` for the mathematical
simplifications.
