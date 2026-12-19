# Correspondence for main.tex, Theorem 2

The Lean native endpoint is `Papers.LowTotalDegree.BCSHalting.Theorem2.exists_pinned_paired_output`.
Programs are Mathlib partial-recursive codes, with a natural number input;
the computable `programWithInput` specializes the program to that input
without affecting its evaluation. The universal machine is one fixed
finite `TM0.Machine` and the tape encoder is total computable. In
particular the existential precision and rational coefficient are fixed
once across program inputs, rather than chosen as functions of arbitrary
machines.

The exposed `PairedOutputSpec` contains a total computable emitter of
positive rational wire rows. Its emitted rows match the exact native
`MachineOutputSpec` list, in order. The content of that specification
is `ExactVerifier` applied to the literal machine-dependent layout:

- Positive normalized row weights, exactly three distinct named variables
  per row, and uniform choice of one of the three slots.
- Attained success probability 1 for a finite-dimensional strategy in
  the halting case.
- Supremum of unrestricted mixed-state, finite-dimensional POVM
  successes at most 914/1000 in the nonhalting case.
- Same-state recovery on both original local spaces for the actual
  independent repetition of the base game. The recovered strategy is
  projective. The paired theorem states this with `RecoveryIntegration.constant`.
  The sharper, separately proved `RecoverySharpConstant.recover_serialized_repetition`
  applies to the identical wire and repeated game and gives the manuscript's
  literal `52000 * B`, with `B = 2 * (12 * K + 9) * K₃`, `K =
  sharpBlockConstant 100`, and `K₃ = sharpBlockConstant 3`. Both local spaces
  and the density agree in the stated conclusion. See `SharpRecoveryAxioms.lean`.

The source chain discharges `AmbientReconstruction` using actual
coordinate reblocking, spectral deletion, minimum-rank class frames,
the exact complementary factor, and an exact tracial quotient
identification. It then uses the original H commutant, not a modified
strategy or a substituted game. The separately audited Vidick port
interprets the same positive wire rows as finite numerical game data.
Disjoint question tags suppress the synchrony branch on the support
of the distribution. Its semidecision threshold 19/20 lies strictly
between 0.914 and 1. Attained perfection is transported separately
from equality of value suprema.

Run the native audit:
```sh
lake build Papers.LowTotalDegree.BCSHalting.Theorem2
lake env lean Verification/BCSTheorem2Axioms.lean
```

See the port's PORT.md for the separate reproducible RE endpoint check.

## Fixed-weight combined endpoint

`Theorem2Sharp.exists_pinned_sharp_paired_output` exports the original
fixed-weight numeric emitter and the exact `52000 * B * η` decoder in
one theorem. It reuses the existing row list and the exact wire law,
attained perfect completeness, and the 0.914 bound; only the recovery
proof is replaced by the sharper proof from `RecoverySharpConstant`.
`RationalVerifierCode.uniformSampler_game` proves game equality for
row duplication using a common denominator, with a hidden uniform ticket
and an independent uniform slot. No change to the visible row or variable
questions is needed.
