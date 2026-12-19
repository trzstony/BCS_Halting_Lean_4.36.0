# Tensor-code grid appendix checkpoint

Scope: the section headed “Tensor codes and a test of two independent points”
in `revision-dec17/main.tex`. Checkpoint 71 verifies Proposition
`grid:transfer` end to end for each fixed finite strategy. For Corollary
`grid:rs`, the verifier reversal and reverse comparison bounds are checked,
but the classical Reed–Solomon robustness proof remains open. Other
appendices are outside the scope of these files. See
`GridTransferCheckpoint71.md` for the integrated endpoints and audit scope.

## Checked from the manuscript

- `GridGeometry`, `GridResampling`, `GridAxisBlocks`, `GridMaskMass`: exact
  conditional axis law, repeated independent points, the factor-`m`
  Hilbert–Schmidt grid variance bound, the per-axis `2α` disagreement-mask
  comparison, and relative distance `(1−α)^m` for the tensor code.
- `GridReplacement`, `GridAxisError`, `GridAxisMaskBound`, `GridPairError`:
  masked-list replacements, the averaged effect-lift identity
  `Θ_a² ≤ e`, square-root lift and axis-mask norm comparison, the two
  POVM losses in the Bob insertion on the ordered-pair experiment, and
  `e ≤ 2δ_a`.
- `GridVariation`, `GridLiftVariation`: the exact bound
  `√(2mα d(W)) + 20√ε` for the difference of actual pair disagreement
  masks once the stated one-point budgets are instantiated for the
  supplied isometries and labeled effects. No common block for two
  independent grid points is assumed.
- `GridM3Bridge`, `GridCompressionError`: the support-leakage Gram bound,
  the compressed square-root substitution, PSD state domination, the ordered
  two-point lift cost, and the exact one-direction identity for the ideal
  blocks agreeing at the first slot and disagreeing at the second. These
  give the M3 operator inequality
  `√d(CW) ≤ √(d(W)/2) + 28√ε + 14√d(Z)` once the separate checked
  bounds are instantiated for the same compressed support and sampler.
- `GridStateCheck`, `GridIterationConstants`: state-preserving check
  costs at `s=2^-12`, coefficient contraction `7/8`, the 160-step mass
  and defect bounds from the manuscript's recurrence, and the final
  four-copy contradiction from its centered outer-fraction estimate.
- `GridCheckOperator`: exact one-sided comparison and defect recurrence
  conditional on M3, plus the nonuniform prefix-cost telescope.
- `GridFullCheckMass`, `GridOffDiagonalCheck`, `GridCheckedMass`: the full
  list loses at most the two capped trace losses. Its discarded off-diagonal
  sublist gives the exact M6 mass recurrence
  `m(C_*W) ≥ m(W) - 2d(W) - 40s⁴`.
- `GridCheckPower`, `GridChallengers`: true 160-step histories satisfy both
  exact M6 recurrences, lose at most `26s²` of the original marginal mass,
  and have prefix defects summing to at most `13s²`. Both chosen challengers
  are feasible; the second uses the `7/8` coefficient contraction rather
  than the old contraction. Their centered score is at least `-28s`.
- `GridCenteredScore`, `GridCenteredMass`: transport the centered signed
  score with Lipschitz constant one and identify its actual appended
  checked-list mass with the rotated covariance pairing.
- `GridOuterM3`, `GridM3Minimax`: Cauchy–Schwarz removes the actual 160
  checks at cost `√(13·160)s + 4·160s²`, the central inverse replacement
  raises the total cost to less than 0.03, and the exact score gives the
  four-copy contradiction. The faithful-support endpoint proves a unit
  predictor with success strictly larger than `7/8` under `d(X) ≤ 2^-96`
  and the exact `GridM3Budget` for all admissible lists. It does not import
  the older one-vector soundness endpoint.
- `GridResidual`, `GridSlotSupport`: arbitrary non-Hermitian list entries
  preserve defect under isometric inclusion; homogeneous M3 on the genuine
  support plus no prediction on the residual range implies the exact residual
  mass bound. Each actual uniform slot incurs at most
  `θ + 2√d(Z)` in the same compressed pair dilation.
- `GridOrderedM3`, `GridSupportVariation`, `GridSamplerM3`: compose the
  actual independent ordered grid distribution with actual conditional-axis
  variation on the same residual support. The aggregate of the two slot
  norms is controlled by the hidden-slot RMS; the two individual slot
  errors are not assumed equal. This proves the exact homogeneous M3
  budget from the displayed one-point axis/pair lift budgets.
- `GridJointSlotError`, `GridFreshReplacement`: exact pointwise rank-one
  single-error inequality and the two-leg norm replacement with separate
  slot maps, including the exact retained fine-outcome probability and
  the manuscript's `10√ε` aggregate cost.
- `GridOptimalResidual`: the actual finite abstaining minimizer has residual
  defect RMS at most `√e+25√s` and no successful predictor on its range.
  The exact compressed-M3 premise then gives abstaining mass at most
  `2^102(d(Z)+ε)` on the same state, including the zero-residual case.
- `GridJointAveraging`, `GridSlotRootBudget`, `GridFreshLost`: the weighted
  joint-error probability averaging and the exact independent base product,
  the original slot effect-to-root and commutator costs, and the exact lost
  column RMS `√s+√(2e)`. The two reweighting directions can be averaged over
  the hidden slot without changing the strategy.
- `GridFreshCost`, `GridCompletedTables`: the independent-pair left norm
  is exactly the returned cost of the feasible point-filtered ensemble.
  The final conditional optimizer endpoint returns a completed ensemble
  at cost `2^130 ε` from the exact fresh boost/weight inequalities.
- `GridPointProbability`, `GridRankOneDefect`, `GridHiddenSlotBudget`:
  the actual slot-effect lift controls the weighted maximum probability
  deviation; the rank-one list has both retained-state marginals and
  defect at most twice that table-error mass; the true hidden-slot average
  controls the sum of the slot RMS budgets at the manuscript constant.
- `GridSingleSlotMass`, `GridFineSlotLaw`, `GridHiddenAverages`,
  `GridRankOneVariation`, `GridOrderedJoint`, `GridOrderedDeviation`,
  `GridJointFineNorm`: identify the true fine and point-predictor masses,
  prove the exact actual ordered-law averaged joint probabilistic remainder
  and exclusive-loss bound, and identify the actual two-leg right norm with
  the fine-outcome accept/error event. The slot mass closeness and maximal
  slot probability changes use the genuine hidden-slot expectation.
- `GridActualJoint`, `GridFreshPairStep`, `GridFreshHiddenMass`,
  `GridFreshCombine`, `GridActualOptimizer`: the genuine finite optimizer,
  not a postulated boost premise, supplies a completed ensemble at exact
  cost `2^130 ε` from the displayed hidden-slot lift, variation, and M3
  inputs. Both orientations of the actual fresh update are averaged.
- `GridOriginalTables`, `GridAxisActualBudget`: realize that ensemble as
  a table POVM, extend it to the original right factor without altering
  the bilateral moments, and derive both axis lift budgets from the
  actual conditional direction average.
- `GridRankOne`: identifies the exclusive-disagreement squared norm on a
  rank-one lift exactly with the product-weighted probability of exactly
  one slot mismatch between independent fine outcome draws.
- `GridConstants`: exact numerical costs used around M3 and in the
  final scalar optimization, including the reduction to `s ≤ 400²ε`,
  `h ≤ 2^129 ε`, and `s+h ≤ 2^130 ε` from the manuscript's operator
  inequalities.
- `GridDecode`: conditional on a table, the axis position remains
  uniform; mean local code distance is bounded by evaluation loss;
  any robust decoding increases evaluation loss by at most the exact
  factor `1+R_m`.
- `GridFinalization`, `GridAxisFinalization`: both POVMs are rounded to
  projective measurements on the original factors of an arbitrary finite
  mixed-state coefficient family. For the actual axis sampler, base-code
  distance supplies both global separation and the whole-axis conversion,
  and all three errors obey `256(r₀+δ_a)`. Here `r₀` is the input mean
  evaluation loss of the one Bob legal-table POVM.

## Integrated verification and remaining scope

- `GridStrategySquare.grid_table_square`: the real strategy's axis rejection
  and hidden-slot pair rejection provide every actual lift, comparison, and
  compressed-M3 input. The exact completed table cost is
  `2^130(mδ_a+δ_p)`.
- `GridStrategyMixed.grid_table_mixed` and `GridDensityLaw`: rectangular
  support extraction and Alice-side purification preserve all relevant
  probabilities, including for singular mixed states. The completed POVM is
  on Bob's original right factor.
- `GridTableDecode.grid_decode_POVM` and `GridTransfer.grid_transfer`:
  decoding gives the actual inflation `1+R_m` and both projective witnesses
  are then rounded on the unchanged original factors. All three costs obey
  the exact manuscript bound.
- `GridReverseRoles`: the real ordered-slot law and the nonnegative branch
  accounting give `mδ_a+δ_p≤6mδ`, point synchrony `≤9δ), and reverse
  axis rejection `≤6δ`. Both reversed comparisons follow using the same
  projective pair.

The remaining proof of Corollary `grid:rs` is classical:
the bivariate agreement theorem at the required strength, the hyperplane
robustness theorem, and the power-of-two grouping/padding specialization.
The general projective result takes the robustness ratio as an explicit
input, just as Proposition `grid:transfer` does.
