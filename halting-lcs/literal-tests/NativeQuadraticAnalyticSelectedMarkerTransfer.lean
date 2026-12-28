import Section8FiniteTransferMarker
import NativeQuadraticAnalyticRootGate

/-! The marker witness of Step 9 is built from the actual selected-corner
signs z_i(1). Only the checked commuting-root and chain identities of
the corner tuple are required. It is not an assumed codeword. -/

noncomputable section
namespace HaltingLCS.NativeQuadraticAnalytic

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.SpectralRoots
open Filter CenterSignRounding RootSystem
open Section8FiniteTransferMarker
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterSignModule
open TracialInvariantSignCorrection CorrectedCodeRootAction Section8CodeBijection
open AbstractBinarySpanAngle BinaryAdaptedCoordinates BinarySpanTransport CorrectedCodeLinearFamily

variable {I A G : Type} [Fintype I] [Ring A] [Group G] [RootSystem I A G]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (Z : ∀ n, Atoms (J n) (Fin (dim n)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "Q" => GroupQuotient (Ω : Filter ℕ) dim
local notation "ρ" => signAction dim (Ω : Filter ℕ) Z φ hPres
local notation "R[" h "]" => Section8RootModuleReuse.roots (I := I) (A := A) ρ h
local notation "Cj" => conjugateSign dim Ω Z φ hPres

variable (Zc : MarkerColumns (I := I) (A := A) dim Ω Z φ)
section MarkedTransfer

open Section8FiniteTransfer Section8FiniteTransferTiling TracialFiniteCodeLists
open HaltingLCS.DesignatedCorner

variable [DecidableEq I]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (Gens : ℕ → Type)
variable (rels : ∀ n, List (RelatorExpr (Gens n))) (marks : ∀ n, RelatorExpr (Gens n))
variable (W : ∀ n, Submodule (ZMod 2) (Free (Gens n)))
variable (hOne : ∀ n, (1 : Free (Gens n)) ∈ W n)
variable [∀ n, One (W n)]
variable (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
variable (L : Coefficients (A := A) (dim := dim) (Ω := Ω) (φ := φ) (fun n => W n) i j hij)

set_option maxHeartbeats 2500000 in
theorem eventually_finite_from_marker
    (P : Transport dim Ω φ i j B)
    (D : Spec dim Ω Z (code (R[hCard])))
    (hD : D.code = readAt (I := I) (A := A) dim Ω Z φ hPres hCard i)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (hOnes : ∀ n, (1 : W n) = ⟨1,hOne n⟩)
    (hRel : ∀ n p, p ∈ rels n → GateSupported (W n) p)
    (hMark : ∀ n, GateSupported (W n) (marks n))
    (hGate : ∀ g : ∀ n, Option (ProductGate (W n)),
        φ (root i j hij (L.limit (fun n => (g n).elim 0 (output (W n))))) =
          φ (root i j hij
            (L.limit (fun n => (g n).elim 0 (left (W n))) *
             L.limit (fun n => (g n).elim 0 (right (W n))))))
    (hKill : ∀ p : ∀ n, Option {p // p ∈ rels n},
      φ (root i j hij (L.limit (relLabel' Gens rels W p))) = 1)
    (hW : Zc.z i (L.limit (markedLabel' Gens marks W)) ≠ 1) :
    ∀ᶠ n in (Ω : Filter ℕ), FiniteMarkedModel (rels n) (marks n) :=
  eventually_finite_of_corner_roots
    (B := B) (dim := dim) (Ω := Ω) (J := J) (Z := Z) (φ := φ) (hPres := hPres)
    (Gens := Gens) (rels := rels) (marks := marks) (W := W) (hOne := hOne) (hCard := hCard) (hij := hij) (L := L)
    (P := P) D hD hd hOnes hRel hMark hGate hKill _ 
    (detect_markerCode dim Ω Z φ hPres Zc hCard hij (L.limit (markedLabel' Gens marks W)) hW)

end MarkedTransfer
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.eventually_finite_from_marker
