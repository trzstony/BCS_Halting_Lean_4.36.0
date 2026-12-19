# Generic part of the fixed-matrix-groups lemma

The original diagonal result remains EJDiagonalKazhdan.diagonal_complex
on the four coefficients, together with EJSigmaGeneration.sigma_generates,
for every dimension at least three. The numerical κ_d is unchanged.

For H⋊P, the actual generated subgroup of matrix units has the finite
union of the manuscript's H and P letters, not all matrix units.
The top subgroup normalizes H. The intersection is trivial by comparing
the top-left block, so H·P factorization is unique. In these coordinates
the actual action fixes L and v and left-multiplies B and c, and the
factorization multiplies by the prescribed semidirect-product law.
The exact all-elements displacement factor is the manuscript's H factor
plus 2/κ_r. A positive integer majorant gives a positive rational
reciprocal Kazhdan constant. Word equality is primitive recursive for
this same finite union alphabet.

For each binary U with dim U ≤ r−3, the coordinate alphabet is literally
the four coefficients at positions i≠j with j outside the reference
span. A complementary elementary word and a unit rectangle commutator
generate every rectangular entry. The split realization is the actual
block parabolic, and its exact all-elements factor is
2/κ_d + (dim U)d(2+4/κ_d), with d = r−dim U ≥ 3.
Transporting this same alphabet gives the result for the original span.
The finite position-and-coefficient list is primitive recursive in the
coordinate list. Word equality does not expand or search for a word for
the chosen conjugating matrix: simultaneous conjugation preserves
equality, so the executable free-polynomial matrix checker runs directly
on the coordinate words. The transport coordinates are finite binary
data, and the group is independent of the chosen reference.

The checked proof for the machine's particular H, P, and P₁ remains
separate. The generic exports are in six BCSHalting modules and were
replayed with the pinned compiler and all project lint options.
