import Section8FiniteTransfer

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace HaltingLCS.ActualCornerErrors
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.SpectralRoots
open AbstractBinarySpanAngle BinaryAdaptedCoordinates BinarySpanTransport
open HaltingLCS.SpectralRoots.Section8FiniteTransfer
open HaltingLCS.SpectralRoots.Section8FiniteTransferDefect
open HaltingLCS.SpectralRoots.Section8TracialOrbit Section8Correction
open TracialUnitaryQuotient

noncomputable section
variable {I A G : Type} [Fintype I] [DecidableEq I] [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (U : (Matrix I I (ZMod 2))ˣ → Seqs dim)
variable (hU : ∀ M, TracialUnitaryQuotient.q Ω dim (U M) = φ (B.hom M))

def actualTableTransport (i j : I) : Transport dim Ω φ i j B :=
  let K := transports (basis_ne_zero i)
  { mat := K.mat (Pi.single j 1)
    maps := K.map_reference _ (basis_ne_zero j)
    unit := U (K.mat (Pi.single j 1))
    lift := hU (K.mat (Pi.single j 1)) }

/-- Keep the actual finite binary table entries when choosing the three
representatives active in the two-column test. -/
def actualTableOrbit (i : I) (b : Columns (I := I)) :
    let K := transports (basis_ne_zero i)
    OrbitReps dim Ω φ (B.hom (K.mat (Pi.single i 1))) (B.hom (K.mat b))
      (B.hom (K.mat (Pi.single i 1 + b))) :=
  let K := transports (basis_ne_zero i)
  { u₁ := U (K.mat (Pi.single i 1))
    u₂ := U (K.mat b)
    u₃ := U (K.mat (Pi.single i 1 + b))
    lift₁ := hU _
    lift₂ := hU _
    lift₃ := hU _ }

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.actualTableTransport
#print axioms HaltingLCS.ActualCornerErrors.actualTableOrbit
