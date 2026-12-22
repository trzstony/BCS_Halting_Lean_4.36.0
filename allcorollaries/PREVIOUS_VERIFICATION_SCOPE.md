# Halting–LCS Lean 4 verification

Manuscript: **The halting problem and binary linear-system games**, discussion
draft 21 December 2026. The original `Halting-LCS.tex` is included unmodified.
Its SHA-256 is
`478436052b094d8e9b2c9aae1acc2e8789551f2856d6902c2587be7d0c18cdb4`.

## Checked statements

Under `HaltingLCS.NativeHaltingLCSSpecification`, in
`native-code-producer/NativeHaltingLCSVerified.lean`:

| Manuscript | Closed Lean declaration | What it states |
| --- | --- | --- |
| Theorem 1, Halting and three-variable systems (`thm:poly`) | `theorem_1_1` | One bit-polynomial map produces a nonempty explicit list of three-distinct-variable row occurrences. A halting input has a positive-dimensional operator solution. A nonhalting input has finite-dimensional entangled value at most exactly `9135/10000`. |
| Proposition 6, Uniform mean defect (`prop:main`) | `weighted_presentation_verified` | The weighted finite presentation and its generator inventory are output in bit-polynomial time. The rational relator law has full support, relators have length at most five, and the marker is one generator. Halting gives a finite quotient detecting the marker; nonhalting gives one uniform positive lower bound on the normalized mean squared defect of every finite-dimensional unitary assignment separating the marker by at least one half. |

The input format is `encPair encNat encNat`: a binary natural-number index
for `Nat.Partrec.Code` and its binary natural-number input. This is an
explicit universal computation encoding; no separate bit-polynomial
conversion from arbitrary transition-table file formats is asserted. The
amplification constant is proved to exist uniformly, as in the manuscript;
the package does not extract a numerical repetition count.

The circuit-level equality is for the same emitted list and weights.
The sampler chooses a uniform row occurrence and then a uniform hidden slot.
Alice sees the row occurrence, Bob sees only the variable name, and
`NativeFinalLegalValue.value_eq_legal` checks the legal-answer convention.
Repeated rows remain separate occurrences. The archive verifies these
two endpoints and their dependency chains; it does not assert a separate
Lean export for every numbered corollary in the manuscript.

## Proof correspondence

1. `NativeActualPrefixSpecification` verifies the marked periodic
   computation and exact registry generated from the encoded input.
   The separate selected-corner and uniform-gap modules prove the analytic
   nonhalting obstruction used downstream.
2. `NativeActualRootModel`, `NativeActualRootSelectedModel`, and
   `NativeActualRootSelectedProjections` identify the actual code test's
   checked model, honest labels, Fourier ticket normalization, designated
   names, and completed relator law.
3. `NativeActualPairedRootCode`, `NativeActualPairedChartJoin`, and
   `NativeActualPairedProjectionJoin` identify the ordered code words
   and exact word costs after installing each model into the actual registry.
   `NativeActualAllRootEvidence.runtimeEvidence` supplies the closed
   evidence for every input, including exact marker and list occurrence
   correspondence. No alternative abstract model is substituted for the
   one tied to the runtime packets.
4. `NativeRuntimeToHaltingLCS` combines this with the exact row compiler,
   operator completeness, and repetition/soundness argument.
   `NativeWeightedPresentationEndpoint` combines the same evidence with
   the finite-alphabet quotient and mean-defect argument. The closed
   endpoints call these without an unproved evidence parameter.

## Reproduce

This is a source archive; it contains no dependency caches or compiler
binaries. Keep the pinned `prior/formal/lean-toolchain` and
`prior/formal/lake-manifest.json`. The verified Lean release is 4.36.0,
commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The pinned manifest
digest is
`b0df67ee404977ed75c3d7b36f666f28bc39b79cbbf1ce22cea16c07ce2f690c`.

1. Check `sha256sum -c SOURCE-SHA256SUMS` from the archive root.
2. On Linux, set up that release with elan. From `prior/formal`, fetch
   only the manifest-pinned dependencies, populate compatible Mathlib caches
   if available, and build the prior library (`lake build`, or the
   `Papers.*` imports listed in `HALTING_LCS_FINAL_REPLAY_ORDER.txt`).
   Do not update the dependency versions. Budget sufficient space for Lean
   and its libraries; the compressed source ZIP is not the build footprint.
3. From the archive root, expose the installed release at
   `toolchain/bin/lean` (for example symlink `toolchain` to the directory
   reported by `lean --print-prefix` run inside `prior/formal`).
4. Build the ordered local dependency closure:
   `python3 replay_handoff.py --run --force NativeHaltingLCSVerified`.
   Then run `./replay_final_endpoints.sh`. It rebuilds the final integration
   modules into an empty output directory, keeping the pinned prerequisite
   library artifacts. This is not a claim of an additional cold build of
   every Mathlib or unrelated prior-library module. See
   `FINAL_REPLAY_AND_AXIOMS.log` for the archived replay and final statements.

The focused audit checks transitive kernel dependencies of the two closed
endpoints and the actual runtime evidence against exactly
`propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, added
axiom, or circular assumption is accepted for these endpoints.

`RELATED_LEAN_REUSE.md` records local and public provenance; upstream
license notices are retained. `OPTIMIZATION_LOG.md` records potential
simplifications to the mathematical proof. The included manuscript is a
discussion draft; review circulation permissions before sharing it beyond
its intended researchers.
