# Grid transfer checkpoint 71

Proposition (grid:transfer) now compiles end to end, in finite mixed
coefficient form, in `GridTransfer.grid_transfer`. The square optimizer's
actual sampler hypotheses are supplied by `GridStrategySquare.grid_table_square`.
It produces the exact manuscript constant `2^130(mδₐ+δₚ)`. Both support
frames preserve every exact rejection probability. The mixed theorem
`GridStrategyMixed.grid_table_mixed` uses an Alice-side purification,
then produces a single original Bob POVM; the coefficient-family loss is
unchanged. `GridDensityLaw.grid_density_unit` and `grid_density_loss`
give the exact normalized density matrix and Born-rule interpretations.

`GridTableDecode.grid_decode_POVM` applies one robust decoder to the Bob
outcomes, preserving the original matrix dimension and giving the exact
standard `1+R` cost on the same state. The verified three-way original
space rounding supplies the final `256((1+R)2^130(mδₐ+δₚ)+δₐ)` bound
for point prediction, whole-table agreement, and whole-axis prediction.

`GridReverseRoles` checks the reverse-order distribution (including
repeated points), the checked slot, the scalar branches from Figures 1
and 2 of Ji–Natarajan–Vidick–Wright–Yuen, and both new reverse comparison
bounds using the same pair of original-space measurements.

Remaining Reed–Solomon corollary work: classical bivariate agreement
and the hyperplane robustness reduction (Chiesa–Manohar–Shinkar), including
the power-of-two padding and final polynomial specialization. These are
not claimed by this checkpoint. Public shared seeds can be fixed at the
start of the result as in the manuscript; the checked endpoint is the
fixed-strategy statement.
