# ALT Theorem 4.3, Step 3 verification route

Reference: Alekseev, Liu and Thom, arXiv:2609.37761v2, Theorem 4.3, equations (4.6)–(4.13).

- ALTLowTransport proves the cut-to-good-corner polar transport and its exact trace, rank, distance and energy accounting.
- ALTGreedyWitness selects actual rank-minimal candidates and builds the terminating trajectory. Earlier cut expansion keeps the candidate-rank cut-off; final cut expansion needs no rank hypothesis.
- ALTGreedyCorrection applies the orthogonal correction to that same finite trajectory, including the initial projection and its energy budget. The corrected family retains the original rank witnesses.
- ALTGreedyClip uses actual spectral cuts of compressed projections and derives the escape bound (4.11) and the transported estimate preceding (4.13).
- ALTGreedyIntertwine derives the local (4.13) error from the literal paired defects in (4.12).
- ALTGreedyDefectSum, ALTGreedyReducing and ALTAlmostExpanding prove the summed actual defect, same-space nearby reducing tuple, and (4.13) uniformly over the lower half of the rank of each repaired block. The reducing tuple is assembled from the existing polar corner errors using row-wise orthogonality.
- ALTLocalPeeling proves the compressed-energy budget for removing a projection from the current remaining corner. ALTPeelAggregate chooses a rank-optimal admissible removal, verifies the strict first-crossing argument, and aggregates the resulting ambient trace and boundary-energy losses.

The subsequent paired unitary construction, scalar-gap recovery, and algebra reconstruction are outside these statements. The pinned ALTPeelAggregate target succeeded (9,295 jobs); the 17-endpoint audit uses only the three standard Lean axioms.
