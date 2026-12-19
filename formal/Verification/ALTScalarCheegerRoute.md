# ALT scalar-gap conversion

Reference: Alekseev, Liu and Thom, arXiv:2609.37761v2, Lemma 4.2 and Theorem 4.3.

- ALTUnitarySplit gives two unitary matrices averaging to a contraction, with exact squared edit costs.
- ALTCornerUnitarySplit extends a corner contraction by the identity on the complement. Equality in the Frobenius norm convexity estimate forces both completion unitaries to fix the complement; subtracting its identity leaves the literal corner unitaries.
- ALTDiagonalCheeger reuses the finite Schmidt layer law and the existing commutator estimate. A nonnegative eigenvalue list with half-size support gives the squared expansion constant. Sorting the general list and taking its median yields two half-size lists whose energies sum to at most the original energy. The trace mean minimizes squared distance to a constant.
- ALTSpectralCheeger transfers this estimate through the actual orthonormal eigenbasis. ALTComplexCheeger extends it from Hermitian matrices by taking real and imaginary parts after conjugation; both energy and variance add exactly.
- ALTCornerGapFrame uses an isometric frame only to compare local and ambient Frobenius norms, traces, and rank. The pair itself is on the literal original-space corner. Jensen's inequality transfers local compressed expansion to the pair; the scaling by rank/dimension is exact.
- ALTActualCornerGaps applies these steps to the actual retained family, proving the stated κ²/2²⁸ scalar gap on every nonzero retained corner.

The pinned actual-corner target succeeded (9,309 jobs); all ten audited endpoints use only propext, Classical.choice and Quot.sound. The global edit accounting and subsequent tracial reconstruction are separate.
