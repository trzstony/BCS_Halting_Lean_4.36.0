# Varying the soundness, December 17 manuscript §9

The threshold is the exact real number
p★ = (1 + u★)/2, where u★ is the positive root of
2455u² + 3267u − 4378 = 0. The numerical value 0.91330518318… is only
descriptive; no rounded constant enters the theorem.

AdjustableNativeEndpoint.exists_pinned_paired_output takes any fixed real
target p > p★. It chooses rational scheduling and weight parameters once
for the entire family and retains the pinned finite universal machine and
the same certified field of size 8192. The emitted function is a total
computable map on program/input pairs. This does not assert a computable
map taking arbitrary real targets as input, a numerical value for the
global precision threshold, or polynomial running time.

The native rows have positive rational weights summing to one, exactly
three distinct variables, and uniform incidence selection. Comparison
rows have branch mass 1 − α and each local branch has mass α/2, with their
exact original conditional laws. The integer emitter uses the already
verified copy schedule at the adjusted effective rational coefficient and
changes only the row masses using the original branch tag. The result
matches the mathematical row list in order, with zero rows removed.

The represented verifier attains perfect finite-dimensional completeness
on halting inputs, and has unrestricted finite-dimensional entangled
value at most p on nonhalting inputs. Its recovery applies to the actual
parallel repetition of the original base game, with projective
measurements on the same two local spaces and exactly the input density.
The bound is

    1040 · B · max{1/(4α), 3/[4(1−α)]} · η,

where B = 2(12K+9)K₃ is the sharp manuscript constant and η is the
adjustable verifier's original rejection probability.

Reproduce with the pinned environment:

    lake build Papers.LowTotalDegree.BCSHalting.AdjustableNativeEndpoint
    lake env lean Verification/AdjustableNativeEndpointAxioms.lean
