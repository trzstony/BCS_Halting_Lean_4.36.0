# Localizing variable H conjugations

`PrecisionHComponent.uniform_selected_h` gives the estimate called
`locH` in Section 6 of revised main.tex. It holds for every actual
selected compiler token, every original H generator, and every contraction
of the selected block. The leading coefficient is the original SOS
constant; one common additive slack tends to zero.

- `PrecisionHLocal` uses the actual compiler's conjugation checks and H
  SOS certificates, then the finite signed-moment argument. There is one
  factor for the length of the conjugation list and no factor for the
  number or ranks of the blocks. The weighted supremum of the raw
  localized deficits is at most 9/k.
- `PrecisionHPolar` identifies the H-weighted polar budget with the
  original summed commutator squares and proves the normalized triple
  replacement cost 4 epsilon_P + 2 epsilon_H.
- `PrecisionHSelected` contributes one nonnegative component-selection
  cost. Its weighted mean goes to zero when the summed fixed-H boundary
  energy does. Selecting with this cost gives both the H polars and the
  raw conjugate slack on that same component.
- `PrecisionHPolarBound` transports the raw estimate to the fully polar
  local energy without increasing the leading coefficient.
- `PrecisionHComponent` specializes the bound to the actual selected
  component and handles the combined vanishing slack.

The finite test list is used literally. Passing from this estimate to
normalization of the entire quotient centralizer also needs an adapter
from arbitrary bounded quotient representatives to supported corner
contractions, or a suitable internal-model representative theorem.

`PrecisionHBoundary.energy_from_commuting_signed` proves the needed
vanishing summed H-boundary energy from exact limiting commutation of
all signed block sums. The variance identity is exact and the finite
maximizing sign profile may vary at each coordinate.
