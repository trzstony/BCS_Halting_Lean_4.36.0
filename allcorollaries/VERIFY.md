# Halting-LCS Lean verification

**Verification complete for the numbered manuscript statements and linked
corollary endpoints identified below.** The strict source replay rebuilt
288 project/port modules against the pinned library artifacts. The final
audit checked 90 exact declarations in 21 successful import groups,
using only `propext`, `Classical.choice`, and `Quot.sound`, or a subset.
The previously delivered two-endpoint archive remains unchanged.

The final source closure identifies 2,239 project sources and 397 directly
named pinned external imports. The configuration, source closure,
successful build-stage ledger and audit are included. There is no
`sorry` or custom axiom dependency in the configured declarations.
This is a native/project-layer rebuild and endpoint audit, not a cold
rebuild of Mathlib or Lean itself.

## Manuscript and machine encoding

The reference is the included December 21 `Halting-LCS.tex` (SHA-256
`478436052b094d8e9b2c9aae1acc2c2587be7d0c18cdb4`).
`MANUSCRIPT_LABEL_AUDIT.md` gives the numbered statement and proof-dependency
map. The verified endpoints distinguish exact manuscript claims from
supporting results and are the declaration names listed in the configured
release audit.

The old endpoints use binary natural-number indices of
`Nat.Partrec.Code` and binary input words. Polynomial complexity in that
encoded index by itself does not establish polynomial complexity in the
length of an ordinary machine description. The checked
`NativeExplicitTableHalting.theorem_for_explicit_tables` and
`NativeExplicitTablePresentation.weighted_presentation_for_explicit_tables`
address that distinction: they use the framed CSLib `Universal.Desc`
explicit deterministic transition-table wire paired with an arbitrary
binary input word. A polynomial-time front end sends this wire and word to
one fixed interpreted program code; `NativeTableInterpreterProgram.program_correct`
proves that its halting agrees with the supplied table and input.
The bounds are in the framed explicit description and input length,
not the size of a potentially expanded index for a separate program.
This verifies the stated concrete table convention, not parsing all
external machine formats. The repetition count is a fixed, existentially
proved positive constant for the compiler; no effective formula for
choosing it from an input is claimed.

## Checked endpoint correspondence

Names beginning `Native` below have prefix `HaltingLCS.` unless the full
namespace is shown.

| Manuscript | Checked declaration and boundary |
| --- | --- |
| Theorem 1, `thm:poly` | `NativeHaltingLCSSpecification.theorem_1_1`, with explicit-table specialization `NativeExplicitTableHalting.theorem_for_explicit_tables`. The actual polynomial compiler returns the nonempty ordered occurrence list, three distinct names per row. Halting gives a finite-dimensional operator solution. The no-case is the exact real 0.9135 bound against arbitrary finite tensor-product mixed states and POVMs. Alice sees the actual row occurrence; Bob sees the variable name. |
| Theorem 2, `thm:trace`; Lemma 3, `lem:trace-vector` | `HaltingLCSTracialLine.polynomial_decoder` checks both field-size alternatives, the same-space PVM, the physical transpose and exact whole-word agreement, plus separate point/whole-line conclusions. `HaltingLCSTraceVector.predictable_vector_parameterized` proves the noncircular alternative vector argument using the earlier independent decoder. |
| Lemma 4, `cvy:bits` | The standalone exports in `NativeStandaloneCVY` include `compile_polytime`, `designated_get`, `emitted_perfect`, `numericBit_at`, `emitted_recovery`, `tests_polynomial`, `catalogue_lengths` and `dimensions_logarithmic`. The native finite table uses the arbitrary rational law itself, including zero-mass bit names; `NativeCVYGeometryExact.exists_emitted` identifies its selected field. Both serialized linear comparison matrices are interpreted on the actual visible question IDs; honest maps are linear, and the decoder uses the original maximally entangled state and original Bob bit POVMs. The explicit width bound is 3168 times the ceiling of log base 2 of one plus the number of bits. |
| Lemma 5, `lem:code` | The joined standalone wire endpoints in `NativeStandaloneCodeSelectedFidelity`, `NativeStandaloneCodeOperational`, `NativeStandaloneCodeWireStability.stability_on_wire` and `NativeStandaloneCodeResources` are strictly checked. They concern the same emitted raw presentation: exact whole ambient additive group, designated and auxiliary labels, positive rational full-support law, width-four relators, and stability for arbitrary physical-tag unitary assignments averaged under the original input law. Finite smoothing keeps zero-weight coordinates in the executable construction, and the final bound returns to the unsmoothed law. |
| Proposition 6, `prop:main` | `NativeHaltingLCSSpecification.weighted_presentation_verified` and `NativeExplicitTablePresentation.weighted_presentation_for_explicit_tables`. These use the actual marked signed presentation and normalized rational law, relators of length at most five, strict marker separation, and the finite witness/uniform nonperiodic gap. |
| Lemmas 7–12 | `MANUSCRIPT_LABEL_AUDIT.md` maps uniform corner estimates and extension, rank-dependent spectral gap, the 1/10000 angle, the actual weighted partition, and reference-pair correction. The recovery/rounding path is connected to the native no-case through `actual_rounded_periodic`; their standalone conventions and hypotheses are retained in the linked declarations. |
| Proposition 13, `prop:weighted-compile` | `NativeWeightedConversion.weighted_conversion`. Exact wire fidelity through ceiling multiplicities, quotient/operator solution completeness and a uniform positive gap on actual uniform three-distinct-variable rows. |
| Corollary 14, `cor:algorithm` | `NativeHaltingLCSSpecification.cor_algorithm`. Actual polynomial wire compiler and constant gap before repetition/comparison. The separate strictly checked `NativeHaltingLCSSpecification.cor_algorithm_explicit_tables` gives the same unamplified result directly for the framed explicit machine-table encoding; sorting changes only within-row order and preserves every occurrence. |
| Proposition 15, `prop:binary` | `NativeBinaryComparison.binary_comparison`. Uses per-question-width binary masks including all zero masks, exact rational finite comparison law, actual literal ticket occurrences, and a width-three reflection solution when the affine input wins perfectly. Padding is only part of the analytic proof of the exact 0.9135 bound. |
| Corollary 16, `cor:decision` | `NativeGridFeasibility.LiteralWire.binary_wire_re_complete_poly`. Same framed binary row wire on both sides of the promise, reductions from all binary RE languages, and RE recognition covering both operator solutions and attained finite perfect strategies. The strict 19/20 value test separates all positives from the 0.9135 no-case. |
| Corollary 17, `cor:mip` | `HaltingLCS.NativeAdaptiveTranscript.mipStar_eq_RE` and `oneRound_mipStar_eq_RE` pass strict focused replay. The actual short-answer fair protocol is checked by `NativeHaltingLCSSpecification.Packed.cor_mip_short_protocol`; fixed repetition supplies the `1` versus `1/2` lower inclusion, with a polynomial verifier and exact one-round physical-score bridge. The adaptive upper direction handles arbitrary normalized finite-dimensional mixed states, unequal local dimensions, and finite local instruments. The focused source and transitive kernel proof-route audits passed. The integrated archive replay and axiom audit also passed. |
| Corollary 18, shared-state dimension | `NativeHaltingLCSSpecification.verified_shared_state_size_corollary`. For every rational threshold strictly between 0.9135 and 1, no computable dimension bound on the positive compiler outputs. Exact finite residual equations and effective rational-grid infeasibility certificates discharge the decision step on unchanged scores; no real-closed-field oracle is assumed. |
| Corollary 19, marked group promise | `NativeGroupPromiseCode.marked_group_re_complete_bits` and `marked_group_for_explicit_tables`. Same group presentation from Proposition 6 with weights erased; finite permutation certificates for the positive case and uniform approximate-representation obstruction for the negative case. |
| Corollary 20, `cor:separate` | `NativeHaltingLCSSpecification.nonhyperlinear_corollary` and `not_hyperlinear_of_mark`. A diagonal construction proves survival of the central involution in the actual solution group of a nonhalting output. Its commuting strategy attains one; its tensor value is at most 0.9135. Every finite-unitary metric ultraproduct homomorphism kills that same nonidentity marker, so the group has no injective such embedding. |

## MIP* proof route

The source-level replay in `MIP_PROOF_ROUTE_SOURCE_AUDIT.log` checks the
pinned narrow port and actual mathematical joins. The kernel proof-route
audit starts from the exported proof terms and follows used constants,
not merely file imports. Its focused pass found 101,320 reachable kernel
constants for the ordinary class equality and 95,620 for the direct short
protocol, with zero unresolved references. It requires the actual native
runtime and short-compiler correctness and execution on the lower route,
and fixed repetition plus the finite strict-score recognition bridge on
the full equality. The upstream Halting-to-game-value formulation is
absent from both proof dependency graphs. The final source replay
re-executes this audit by compiling `NativeMIPProofRouteAudit`; the
valid fresh proof-route checkpoint was audited again with the endpoint set.

## Reproduce and inspect

1. Use the pinned Lean 4.36.0 release, commit beginning `611c117bfaf7`,
   and the Lake manifest in `prior/formal`, SHA-256
   `b0df67ee404977ed75c3d7b36f666f28bc39b79cbbf1ce22cea16c07ce2f690c`.
   Install/build the pinned prerequisites as described by the original
   archive instructions and `COROLLARY_RELEASE_WORKFLOW.md`. Preserve
   upstream source and license notices in `COROLLARY_PROVENANCE.md`.
2. Once the final endpoint configuration exists, run:
   ```sh
   ./replay_corollary_endpoints.sh \
     --checkpoint-dir .corollary-replay-checkpoints --time 600s \
     > FULL_COROLLARY_REPLAY_AND_AXIOMS.log 2>&1
   ```
   A private checkpoint directory may also be populated by `--partial`
   with a provisional configuration and a separate plan/log. That run
   never yields the release marker. Exact source/import identities,
   prior artifact identities, the pinned manifest and Lean binary, and
   rehashed artifact bytes govern reuse. Use `--clean-local` for a new
   native rebuild against the pinned Papers dependencies; neither mode
   asserts a cold rebuild of Mathlib or of Lean itself.
3. Inspect the final source-closure manifest and audit. The focused
   endpoint checks reported only `propext`, `Classical.choice`, and
   `Quot.sound` (or a subset). A final success marker requires every
   configured declaration to resolve and pass its transitive
   `#print axioms` check, source/config hashes to remain stable, and
   the count of rebuilt plus strictly replayed checkpoint modules to
   be recorded. The source-only packager independently validates those
   inputs, rejects Lean admissions/new axiom syntax in changed native
   sources and excludes caches, credentials and private paths.

## Import boundary and evidence

Each required source module compiled and the endpoint audit ran against the
same immutable configuration and exact source/dependency identities. The
standalone weighted-conversion branch and part of the older bundled
general-law branch cannot be co-imported in one Lean environment as
packaged: both define the kernel name for `PairRegistry.recOn`. The
colliding `PairRegistry` structure declaration is byte-identical in the
bundle and the standalone source. This is a public-name collision during
co-import, not a failed proof or divergent mathematical definition.
The successful audit separates that import group and validates each declared
endpoint against its proper source path. No umbrella import of all
endpoint modules is claimed.

For replay of this exact audit, populate the strict project checkpoints
using the original replay or the optional cache-only seeder, then use
`audit_corollary_checkpoints_batched.py --checkpoint-dir .corollary-replay-checkpoints`.
The original monolithic audit is not a release requirement. The batched
auditor checks all required checkpoint contents and source hashes before
issuing the full marker.

- `FULL_COROLLARY_REBUILD_STAGE.log`: successful strict job evidence for
  all 288 rebuilt project/port modules.
- `FULL_COROLLARY_REPLAY_AND_AXIOMS.log`: exact final grouped check,
  pinned closure, and full marker.
- `MIP_PROOF_ROUTE_SOURCE_AUDIT.log` and
  `native-code-producer/MIP_PROOF_ROUTE_KERNEL_AUDIT.log`: separate
  manuscript proof-route checks.
