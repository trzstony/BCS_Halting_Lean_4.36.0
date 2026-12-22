# Standalone binary comparison (prop:binary)

This is independent of the halting compiler and covers arbitrary finite
binary affine projection data with a separate dependent width at each
Alice question and arbitrary finite Bob width. Finiteness gives a common
bound on Alice widths; the reusable base game ignores unused answer bits.

NativeBinaryComparisonUnpadded implements the true dependent mask type
Fin(width x) → ZMod 2 and sends Alice the occurrence (x,y,h,s) and Bob the
tagged variable name, never the hidden slot. Unpadded sampling agrees
exactly with padded uniform masks after prefix restriction. Proof uses the
constant-fiber averaging identity rather than postselecting or changing a
probability constant. Reflecting the result into the padded comparison
game bounds its value by the existing exact 0.9135 proof (for affine value
at most 10^-6).

NativeBinaryComparisonPerfect extends the affine projectors to the actual
X/D/Y variables. Zero-padding preserves the shifted mask, so the checked
reflection family on the same m-dimensional space gives commuting
reflections and exact parity for each supported unpadded row.

NativeBinaryComparisonTickets duplicates each rational row according to its
integer numerator over the common positive denominator. Alice sees each
new ticket separately. This extra label does not weaken soundness: fix
Bob's measurements and shared state and choose a best Alice POVM among the
identical-row ticket occurrences for each original row, comparing their
uniform average to the maximum. Empty fibers have zero original mass.
The ticket value comparison therefore holds for arbitrary shared
finite-dimensional mixed states and POVMs, including off-support choices.

NativeBinaryComparisonProposition joins the exact row identities, ternary
distinctness, actual rational uniform-duplication ticket protocol, perfect
operator completeness and 0.9135 entangled soundness. Consult successful
strict logs before claiming it as a release endpoint.
