# Projection-game hardness: source clauses and curve geometry

These modules formalize prerequisites for `hard:projection` in
`revision-dec17/main.tex`. They do not state the final NP-hardness
result for projection games.

- `ProjectionPCPClause`, `ProjectionPCPClauseLaw`, and
  `ProjectionPCPNonempty`: exact width-three literal slots and row
  indices, preserving order and repeated literals/clauses. The uniform
  row rejection rate is exactly `countUnsat / length`. An empty
  formula can be replaced by a satisfiable nonempty one without
  changing any positive-gap instance. The fixed repeated-literal
  contradiction has unsatisfied fraction exactly one-half.
- `ProjectionPCPGrid`: arbitrary grid values extend to an ambient
  polynomial of total degree at most m(h−1); arbitrary original
  assignments extend with unoccupied positions filled by zero.
- `ProjectionPCPCurves` and `ProjectionPCPLineLaw`: derive the
  exact forced-node equations and noise-induced uniform marginals
  on both sides of the curve construction. Removing p distinct
  nodes leaves q−p parameters. The canonical line parameterization
  gives the ordinary line law.
- `ProjectionPCPCurveRestriction` and `ProjectionPCPFieldCurves`:
  exact evaluation and degree multiplication for pullback, the
  honest Frobenius lift on the degree-three outer curve, and the
  degree-4s inner answer matching all four prescribed nodes.
- `ProjectionPCPCurveRoot` and `ProjectionPCPCollisionTransfer`:
  half-distance after omitting the nodes, and factor-two recovery
  of polynomial mismatch for parameter-independent finite answer laws.
- `ProjectionPCPNodeReadout`: at distinct nodes, the clause
  evaluation bits range independently, also when a free auxiliary
  bit is appended.
- `ProjectionPCPErrorBudget`: numerical bounds from the paper
  once the matching transfer inequalities are supplied.

The pinned CslibFrontier dependency
`Computability.PCP.Approximation.MaxExactThreeSAT` already supplies
native MAX-E3SAT hardness at satisfaction cutoff
1 − 1/(3 · 2^77), including the exact multiplicity-preserving
padding and fixed contradiction for any empty clause. This is distinct
from the eventual theorem's positive gap against entangled strategies.

## Checked field verifier and soundness

The field-question sampler implements all three private-coin checks. Its
field alphabet is a fixed coefficient vector.
`ProjectionPCPFieldFromFormula.perfect_of_satisfiable` and
`ProjectionPCPFieldScore.perfect_classicalWin` give a winning
deterministic strategy on the unmodified questions.

`ProjectionPCPFieldSoundness.formula_field_soundness` proves, for every
finite-dimensional mixed-state strategy,

```
formula.unsatVal ≤ 5000 * sharpBlockConstant 100 ^ 2 * fieldLoss
```

Both line applications use `BCSHalting.sharp_line_absolute` on the
original state and spaces. In particular, the constant is the exact
December value K = 256(1 + 101·2^122). The checked chain includes the
original hidden-parameter collision estimates and the 36K, 126K, 39K,
and 2268K² bounds. Pinned strict target log:
`../projection-pcp-field-exact-K-fourth.log` (10,665 jobs). Nine named
soundness declarations in `ProjectionPCPFieldSoundnessAxioms.lean`
use only `propext`, `Classical.choice`, and `Quot.sound`, as recorded
in `../projection-pcp-field-exact-K-axioms.log`.

## Checked short-answer primitives

`ProjectionPCPShortTables` proves the exact legal truth tables for the
even triple, bit equality, and two affine clause gates, with four answer
names and legal duplication where needed. `ProjectionPCPShortVerifier`
proves that the pair of questions identifies the hidden slot of a
projection from a four-element answer alphabet to one bit.
`ProjectionPCPShortOccurrence` proves the twofold domination of both
non-target repair slots by uniform nonzero masks, even after fixing
the target occurrence. Its parity transfer uses one joint law.

The pinned native target passed 10,333 jobs
(`../projection-pcp-short-core-native.log`). The ten audited declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`
(`../projection-pcp-short-core-native-axioms.log`).

The ordered parity branch is checked on both original spaces:
`ProjectionPCPShortUniformDecode.loss_exact` identifies the actual
ordered-slot loss, and `decode_uniform` supplies both projective
word measurements, point consistency, and complete-word consistency
with the exact K₃ = `sharpBlockConstant 3`.
`ProjectionPCPShortRepairChain` verifies the alternating POVM chains
and same-joint-law propagation of parity. `ProjectionPCPShortWordReadout`
recovers the encoded vector on codeword support. The eight named
declarations in `ProjectionPCPShortDecodeAxioms.lean` use only the
three standard axioms (`../projection-pcp-short-decode-axioms.log`).

The checked arbitrary-coordinate estimate is
`ProjectionPCPShortOccurrenceBudget.occurrence_450`: under the actual
repair-experiment budget inputs it bounds the mean raw-to-decoded bit
mismatch by 450K₃ζ, without assuming a uniform target coordinate.
`ProjectionPCPShortParityTransfer.vector_detection` lifts the
nonzero-mask test to the recovered full vector. The seven named
declarations in `ProjectionPCPShortOccurrenceBudgetAxioms.lean`
use only the three standard axioms
(`../projection-pcp-short-occurrence-budget-axioms.log`).

`ProjectionPCPShortFieldAverages` checks the normalization and
positive-linear averages of the literal endpoint, constraint and
occurrence laws. `ProjectionPCPShortFieldPerfect.honest_short_words`
constructs one compatible set of honest encoded answers from any
perfect field strategy, including a single auxiliary bit for each
clause question shared across all occurrences.

The complete analytic comparison is checked on the literal three-branch
law. `ProjectionPCPShortDecodedBudget.exists_decoded` chooses the two
same-state codeword measurements using the sharp block theorem.
`ProjectionPCPShortFieldSoundness.recovered_field_loss` carries the
averaged occurrence and decoded comparisons back to the field verifier.
`ProjectionPCPShortAnalyticEndpoint.formula_short_gap` applies the
checked field theorem, giving at least
`unsatVal / (5 * 10^8 * sharpBlockConstant 100^2 * max 1 (sharpBlockConstant 3))`
rejection on the exact short law for every original mixed strategy.
The component sources passed pinned strict-direct replay
(`../projection-pcp-short-field-direct-thirtieth.log`,
`../projection-pcp-short-field-direct-thirty-first.log`), followed by
the focused native Lake build of `ProjectionPCPShortAnalyticEndpoint`
(`../projection-pcp-short-analytic-native.log`, 10,749 jobs).
The named endpoint audit is `ProjectionPCPShortAnalyticAxioms.lean`.
The analytic endpoint takes a strategy in original visible question
names. The finite-game strategy adapter and polynomial-time reduction
are separate modules.

## Optional fair-bit normalization

`ProjectionPCPFairCoinRounding.exists_fair_bits_half_gap` floors dyadic
weights, rounds up just the residual number of positive entries, and realizes
the resulting law with exactly the stated number of fair bits. Its pinned
native audit is recorded in `../projection-pcp-fair-coins-native-axioms.log`.

`ProjectionPCPShortDyadicGame.exists_dyadic_projection` applies this to
the literal rational short verifier. The original visible alphabets,
positive pair support, and projection predicate are unchanged. Every
deterministic policy is perfect in one game exactly when it is perfect in
the other. For every original gap `c > 0`, the same selected dyadic game
has entangled gap at least `c / 2` if the original has gap `c`.
The proof reuses the same mixed state and POVMs. For exact support (not merely
support containment), its bit bound also ensures the floor of every positive
mass is positive: it uses `clog 2 (L + ceil (2 M / c) + 1)`, where `M`
counts positive visible pairs and `L` is the sum of their rational
denominators. No decision about satisfiability is needed to choose the law.
The focused native Lake target passed 10,515 jobs
(`../projection-pcp-dyadic-transport-native.log`). The six endpoints in
`ProjectionPCPShortDyadicAxioms.lean` use only propext, Classical.choice,
and Quot.sound (`../projection-pcp-dyadic-transport-native-axioms.log`).

## Pinned MAX-E3SAT replay

The direct wrapper in `../drafts/ProjectionPCPGap.lean` has been
compiled and audited in a temporary source-built overlay. Its
`nonempty_gap_npHard` is the unconditional source problem used by
the manuscript, with a native polynomial-time reduction and no
gap premise. The independent source-only overlay replay below does not require
repair of the ordinary CslibFrontier build-artifact cache.

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
The manifest pins CslibFrontier to
3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c (release-v4.36.0).

From the formal project directory, with the pinned toolchain on PATH
and `ProjectionPCPNonempty` built, use:

```sh
src="$PWD/.lake/packages/cslib-frontier"
overlay="$(mktemp -d)"
mkdir -p "$overlay/CslibFrontier"
cp -as "$src/.lake/build/lib/lean/CslibFrontier/." "$overlay/CslibFrontier/"
lake env python3 Verification/replay_projection_pcp_overlay.py "$src" "$overlay"
cp ../drafts/ProjectionPCPGap.lean Verification/ProjectionPCPGapAxioms.lean "$overlay/"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"
  lean -DautoImplicit=false -DwarningAsError=true -o ProjectionPCPGap.olean ProjectionPCPGap.lean
  lean -DautoImplicit=false -DwarningAsError=true ProjectionPCPGapAxioms.lean
' _ "$overlay"
```

This creates symlinks to already-built imports and compiles only
missing objects from the local pinned source. It does not copy a
broad cache, alter an imported source, or mutate an existing artifact.
The six declarations in `projection-pcp-gap-axioms.log` use only
propext, Classical.choice, and Quot.sound.

SHA-256:

- lake-manifest.json: b0df67ee404977ed75c3d7b36f666f28bc39b79cbbf1ce22cea16c07ce2f690c
- ProjectionPCPGap.lean: cb66ff180cd48718fa1c798a1e64db48732266ac6cfb7e7baf3bd08ecb24717d
- replay_projection_pcp_overlay.py: b3b74a75da65a97a63987d1b62deb8fead18d34cee3e13b1a0719212d321c6de
- ProjectionPCPGapAxioms.lean: 2875aa4855d28eb28ff8f83c9a75751e86527e472fd4a020521d92bfd6b4ba27

The ordinary Lake build stopped at code 13 writing the existing
read-only hardlinked `DegreeClosure.ilean` in CslibFrontier's build
output for `Computability/Machines/Turing/MultiTape/Internal`.
A reversible local repair is to record its hash, move just that
generated file to a unique name on the same filesystem, and retry
the pinned Lake target so Lake writes a fresh inode at the original
path. Keep the original file until replay has passed. Do not chmod,
truncate, or overwrite any existing hardlink, and do not copy the
temporary object files into an ordinary Lake build: that loses
Lake's normal trace/facet bookkeeping.
