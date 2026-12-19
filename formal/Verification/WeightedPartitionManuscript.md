# Weighted expanding partitions, §6

- `WeightedSmoothingSequence.partition_sequence` isolates the arbitrary
  finite-weight part of the proof. For any sequence of symmetric weighted
  walks with rows summing to the original probability weights, the two
  bounded-test smoothing controls imply an exceptional block of vanishing
  mass, expansion at κ/64, and vanishing total outgoing boundary. It uses
  the manuscript's quantitative smoothing and greedy replacement estimates.
  The two controls are explicit inputs in this generic statement.
- `WeightedPartitionFixed.approximate_by_union` chooses each actual minority
  side by comparing its mass with half that of its block. It gives the
  finite same-weight approximation estimate for every cut, including
  arbitrary tie breaking and an exceptional block. The limit theorem
  `tendsto_union_of_small_boundary` lifts it to a representative that is
  literally a union of blocks at each index.
- `blockConstant_energy` and `tendsto_blockConstant_energy` prove the converse
  energy estimate for bounded block-constant functions: only crossing
  edges contribute, at most twice the total directed boundary.
- `held_variance` and `tendsto_held_variance` prove the generic conditional
  variance estimate on selected expanding positive-mass blocks with
  exits replaced by holding. The original relative outward boundary is
  the additive slack; as it and the held-walk energy vanish, the weighted
  distance to a scalar vanishes.

- `WeightedUniformSmoothing` obtains one uniform variance tolerance
  from the hypothesis for all bounded selections, and
  `WeightedPowerDiagonal` obtains a common increasing walk depth.
  `WeightedCompletedSmoothing` derives the two finite smoothing controls
  from an abstract completed-space spectral gap with an explicit bounded
  lift, distance/energy limit, and power-intertwining realization.

The concrete tracial-center pipeline proves the required smoothing inputs
from its actual spectral-gap theorem in `CenterSlowAmbientControls` and
`CenterTracialPartition`. The files above do not claim an independent
fully abstract tracial ultraproduct construction for every lazy Markov
family. Constructing the abstract realization itself and identifying the general
fixed algebra as a von Neumann subalgebra remain separate from these
generic finite and completed-space estimates.
