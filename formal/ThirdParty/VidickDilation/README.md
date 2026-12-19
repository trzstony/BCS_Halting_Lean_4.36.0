The Lean module Papers.LowTotalDegree.BCSHalting.VidickDilation adapts
MIPRE/Foundations/Dilation.lean from vidick/MIPRE-formalization, pinned at
5926bdff5db621f44682a101007ef2fe3ae8d970. Copyright 2026 Thomas Vidick.
Licensed under the Apache License, Version 2.0 (see LICENSE).

This port keeps the common dilation construction and omits downstream
vector transport lemmas. It changes the namespace and imports for the
Lean 4.36.0 project and updates deprecated if-then simplifier names.

The BCS Halting `PerfectIncidence.lean` module also adapts the finite
diagonal-sum calculation from `MIPRE/LCS/EPR.lean` at the same pinned
commit. It uses the existing normalized EPR state, explicit transposition
on Alice's side, and the manuscript's directed incidence distribution.
