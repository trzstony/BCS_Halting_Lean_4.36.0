# LIN_MIP_standalone2.tex: revision-specific verification

## Exact manuscript and scope

The source of truth for this follow-up is the user-supplied
`LIN_MIP_standalone2.tex`, SHA-256
`7370c2cac43c6237f0d7418b8d525025295f8ac03ac376bcec79e6520dec2a2d`.
The comparison input, `LIN_MIP_standalone.tex`, has SHA-256
`bc3b8fb5355e5eac4a7a68a1450f21ff1367569aaf5e3806df2308dfb747d141`.
These are distinct from both the rewritten `Halting-LCS.tex` and the
`LIN_MIP_standalone1.tex` named by Xingjian Zhang's README (not present
in the user archive). This audit uses the actual standalone2 text, not
an inferred version from the collaborator's conditional theorem.

The unified diff against the supplied predecessor has twelve hunks.
All mathematical changes in those hunks are covered by the following
checked declarations. This is a human source-correspondence audit;
Lean proves the listed precise formal statements rather than parsing
the prose of the manuscript.

| standalone2 location | Change | Checked implementation |
|---|---|---|
| 64–65 | Blue revision markup | Editorial only. |
| 501–525 | Degree eight becomes degree two; intermediary variables; remove the query about whether to include the improvement | `NativeQuadraticTile.lean`: `formula`, `augment`, `recover`, `unique_extension`. `NativeQuadraticSyntax.lean`: `relators_degree`. Actual `NativeQuadraticPrefix.emit` and `denseOutput_exact` link the same polynomials to the concrete compiler. |
| 565–577 | Degree-four coefficient space containing every product of two degree-two polynomials | `NativeQuadraticDimensions.degree_four_product_detecting` (the declaration namespace is `HaltingLCS.NativeQuadratic`); `NativeQuadraticWire.productVector`, `secondArray_dimensions`, `productVector_polytime`. |
| 761–766 | Only degree-two multiplication factors, not an algebra closed under multiplication | Actual `NativeQuadraticWire.productVector`, `NativeQuadraticAnalyticSelectedActualApproxRoots` and `NativeQuadraticAnalyticSelectedActualGateQuotient` extension path; checked `uniform_quadratic_separation`. The old proof of polynomial extension is reused through exact interfaces, not as an assumed degree-eight result. |
| 1368–1375 | Degree-two marked finite algebra witness | `NativeQuadratic.finite_model`, `marker_wordEval_agrees` and `NativeQuadraticJoinedCompiler.halts_iff_periodic`; the same prefix and register are checked by `prefix_tiles_exact` and `register_spec`. |
| 1455–1480 | Support splitting, inverse relations, commuting translations, a_j/p_i/h_ij definitions, forbidden h_ij Q_k, linear marker; unique extension and restriction preserving marker; 3T+2 auxiliary letters, O(T²) equations, degree-two gates | `NativeQuadratic.formula`, `old_relations`, `marked_agrees`, `augment_valid`, `recover`, `unique_extension`, `relators_degree`, `marker_degree`. New `standalone2_auxiliary_count` shows exactly 3T+2, `standalone2_emitted_equations` gives exactly 4T²+15T+36 indexed occurrences (including zero placeholders), and `NativeQuadraticPrefix.emit_agree` / `denseOutput_exact` identify actual serialized circuits. |
| 1481–1489 | Affine-linear optimality obstruction | `NativeRevisionAffineBarrier.both`, `scalar_iff`, `decidable_feasibility`, `no_affine_reduction`. The checked decision procedure uses finite Boolean enumeration rather than Gaussian elimination; both establish decidability, which is all the optimality argument needs. |
| 1490–1512 | V1 degree 2, V2 degree 4; product law detects a nonzero functional with probability at least 1/16 | `NativeQuadratic.coefficient_dimension_exact`, `degree_four_product_detecting`, `NativeQuadraticWire.productVector`; actual registry width and padding in `NativeQuadraticJoinedCompiler.register_spec`. |
| 1976–1983 | Exact extension starts from degree-two factors | Same actual extension path as above through `NativeQuadraticAnalyticSelectedActualGateQuotient` and the selected finite code, then `QuadraticSelected.rounded_quadratic_periodic`. |
| 3177–3186 | Explicit V_i dimensions sum_{j=0}^{2i} t^j (auxiliary letters counted) | `NativeQuadratic.coefficient_dimension_exact`, new `standalone2_actual_widths` directly ties this formula to the degree-two *emitter* width and degree-four *product-vector* length. `NativeQuadraticJoinedCompiler.outputData_polytime` and `NativeRevisionQuadraticFinal.all_counts_polytime` give actual polynomial runtime; `exact_output_count` gives exact final list occurrence count. |
| 3435–3633 and 3894 onward | Move the consequences before the appendix and comment out open quantitative questions | Mathematical corollaries reviewed below. The commented open questions require no proofs. |

Module names above identify files; declaration namespaces are as given
in the source. New direct audit module:
`native-weighted-law/NativeStandalone2QuadraticAudit.lean`. It checks
the concrete occurrence count and word-array dimensions rather than
merely the cardinality of an unrelated abstract presentation. The rank
in `NativeLiteralFiveTemplates.manuscriptRank` is 10^12; the actual
`weighted_presentation_revised` proof instantiates uniform separation at
this rank.

## Field-size distinction (important)

Standalone2 **does not prescribe the smaller-field change**. Its lines
883–886 use q >= C(d+1) or q >= 8(m+1)(d+1)^2; line 1593 explicitly
takes the least power of two at least max(h, 8(m+s+1)(b+1)^2).
Lines 1714–1718 explicitly use the least power of two at least
max(8(L+1)(d+1), 8(2m+2)(d+1)^2).

The concrete compiler uses these larger-field targets:
`NativeCVYLines.manuscriptTarget` and `manuscriptFieldBits`;
`NativeFieldMasks.kernelTarget`, `fieldWidth`, `kernelFieldSetup`.
They are not just unused parameters: the actual
`NativeQuadraticJoinedCompiler.outputData` uses
`NativeKernelCompletePacketRuntime.packets`;
`NativeCVYDensePackets.densePackets` uses actual dense locations
(`NativeCVYDenseLocations.nativeLocations_exact`), and
`NativeActualPacketCoreLaw` identifies the packet law at
`manuscriptFieldBits`. The actual kernel grid uses
`fieldWidth (kernelTarget N)` (`NativeKernelGrid.lean`), with the
exact modulus and alphabet supplied by `NativeFieldMasks`.
Thus the two larger targets match standalone2's stated construction.

The smaller targets (b+1)^2 and L(2d+1) belong to the **different**
rewritten Halting-LCS.tex. The earlier release verifies these smaller
field components separately, but does not integrate them into the
actual emitted packet chain. That limitation remains for that other
manuscript. It is not a missing standalone2 revision.

## Relocated consequences: exact standalone2 statements

We added direct checked standalone2 endpoints rather than relying only
on stronger results for a slightly different promise.

| Manuscript result | Exact endpoint |
|---|---|
| thm:linmip-halting (0.9135) | `NativeRevisionQuadraticFinal.linmip_halting`, on the actual new quadratic compiler; `theorem_1_revised` strengthens the negative threshold to 0.9134. |
| cor:re, both finite-dimensional yes-cases and **general-input** rejection at 0.9135 | `NativeGridFeasibility.LiteralWire.standalone2_binary_wire_re_complete`; new direct wrapper retains the unchanged polynomial quadratic emitter and checks the full 0.9135 promise, not just 0.9134. |
| cor:mip | `NativeRevisionQuadraticMIP.cor_mip_short_protocol`, `NativeAdaptiveTranscript.quadratic_mipStar_eq_RE`, `quadratic_oneRound_mipStar_eq_RE`; the base protocol is unrepeated with two-bit/one-bit answers, constant repetition only for conventional MIP*. |
| cor:dim, no computable local dimension bound in system bit length | `NativeRevisionConsequencesActualGrowth.standalone2_dimension`; explicit fixed-threshold theorem for all large k and every computable bound. |
| Unnumbered group corollary, relator length at most five | `NativeRevisionGroupQuadratic.standalone2_marked_group_re_complete_five`; actual quadratic presentation before optional length-three conversion, positive marked finite quotient and negative arbitrary-dimensional normalized Hilbert–Schmidt obstruction. |
| cor:group, an actual output with perfect commuting strategy and no finite-unitary ultraproduct separating marker | `NativeRevisionConsequencesActualQC.standalone2_group_corollary`, `no_hyperlinear_embedding`. |
| cor:qc-promise and final statement for every nonhalting input | `NativeRevisionConsequencesActualQC.actual_quadratic_every_output_commuting`, new `standalone2_every_nonhalting_group` proves every output has a perfect commuting strategy and nontrivial marker, and every negative output kills it in all such metric ultraproducts; polynomial self-code reduction on the exact fixed compiler. Together with general-input RE recognition this gives the stated additional promise. |

The other numbered analytic lemmas (including the tracial decoder,
weighted bit reading, exact group extension, spectral estimates,
correction, and binary comparison) are not changed by the standalone2
diff beyond the revised factor spaces noted above. The checked prior
lemma library and actual quadratic analytic instantiations are mapped
in `MANUSCRIPT_LABEL_AUDIT.md`, `REVISION_COMPARISON.md`, and
`REVISED_VERIFICATION.md`. The approximation-hardness appendix is
not changed by this diff, apart from section relocation; this report
does not assert a separate line-by-line machine formalization of every
unchanged appendix observation.

## Follow-up verification

The five additional modules are registered in the canonical Lake
configuration, additive to the earlier 42-target / 94-check release.
Pinned Lean 4.36.0, canonical build completed with exit 0 (15,152 jobs):

```bash
lake --no-ansi --fail-fast build \
  +NativeStandalone2Decision:olean +NativeStandalone2Dimension:olean \
  +NativeStandalone2GroupFive:olean +NativeStandalone2Nonhyperlinear:olean \
  +NativeStandalone2QuadraticAudit:olean
```

The named checks and result of individual imported endpoint queries
are in `STANDALONE2_AXIOMS.log`; the five new sources are in
`STANDALONE2_SOURCE_SHA256SUMS`. No earlier theorem was weakened or
replaced. There are no new axioms, sorry, or admit in the new proof
sources. All new conclusions use only propext, Classical.choice and
Quot.sound (one reused degree lemma uses just propext and Quot.sound).

All 14 follow-up named checks passed in independent processes importing
the canonical target modules, with warnings treated as errors. Of these,
9 name new theorem declarations and 5 expressly re-audit earlier
quadratic declarations. The earlier release manifest records its
historic commit (0b53a3d9a068dbdce6031eed37b1692f3fe69f08); the changed
Lake configuration and the new documents are covered by
`STANDALONE2_RELEASE_MANIFEST.json`.
