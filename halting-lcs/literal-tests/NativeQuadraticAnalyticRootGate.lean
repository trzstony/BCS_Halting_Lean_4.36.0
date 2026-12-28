import Section8FiniteTransfer
import Section8FiniteTransferTiling
import Section8FiniteTransferReps
import Section8FiniteTransferRootGate
import NativeQuadraticAnalyticFiniteTransfer

/-! Step 10 starts from the genuine selected-corner root tuple. Gate
relations and relator killing are used as identities of its limit roots;
nontriviality is witnessed by the changed sign of Step 9. -/

noncomputable section
namespace HaltingLCS.NativeQuadraticAnalytic

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.SpectralRoots
open Filter Matrix CenterSignRounding RootSystem AbstractBinarySpanAngle AbstractColumnStabilizer
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterSignModule
open TracialInvariantSignCorrection TracialFiniteCodeLists
open CorrectedCodeRootAction FiniteClassModule
open Section8FiniteTransfer Section8FiniteTransferTiling Section8FiniteTransferRootGate HaltingLCS.DesignatedCorner

variable {I A G : Type} [Fintype I] [DecidableEq I] [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (Z : ∀ n, Atoms (J n) (Fin (dim n)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "ρ" => signAction dim (Ω : Filter ℕ) Z φ hPres
local notation "R[" h "]" => Section8RootModuleReuse.roots (I := I) (A := A) ρ h
local notation "Cj" => conjugateSign dim Ω Z φ hPres

variable (Gens : ℕ → Type)
variable (rels : ∀ n, List (RelatorExpr (Gens n))) (marks : ∀ n, RelatorExpr (Gens n))
variable (W : ∀ n, Submodule (ZMod 2) (Free (Gens n)))
variable (hOne : ∀ n, (1 : Free (Gens n)) ∈ W n)
variable [∀ n, One (W n)]

variable (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
variable (L : Coefficients (A := A) (dim := dim) (Ω := Ω) (φ := φ) (fun n => W n) i j hij)
variable (P : Transport dim Ω φ i j B)
include P in
set_option maxHeartbeats 2500000 in
theorem eventually_finite_of_corner_roots
    (D : TracialFiniteCodeLists.Spec dim Ω Z (code (R[hCard])))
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
    (c : code (R[hCard]))
    (hDetect : Cj (root i j hij (L.limit (markedLabel' Gens marks W))) ((evaluate (R[hCard]) j c).toMul) ≠
      (evaluate (R[hCard]) j c).toMul) :
    ∀ᶠ n in (Ω : Filter ℕ), FiniteMarkedModel (rels n) (marks n) := by
  let U := opTransfer (B := B) (dim := dim) (Ω := Ω) (J := J) (Z := Z)
    (φ := φ) (hPres := hPres) hCard hij L P D hD hd
  refine eventually_finite_model (l := (Ω : Filter ℕ)) (S := fun n => D.low n)
    (C := code (R[hCard])) (D.data hd) (D.additiveTransfer hd) Gens rels marks W hOne U hOnes hRel hMark ?_ ?_ ?_
  · intro g
    change representation (R[hCard]) (L.limit (fun n => (g n).elim 0 (output (W n)))) =
      representation (R[hCard]) (L.limit (fun n => (g n).elim 0 (left (W n)))) *
      representation (R[hCard]) (L.limit (fun n => (g n).elim 0 (right (W n))))
    rw [← map_mul]
    exact root_image_equiv dim Ω Z φ hPres hCard hij _ _ (hGate g)
  · intro p
    exact root_identity_kills dim Ω Z φ hPres hCard hij _ (hKill p)
  · exact changed_sign_detects dim Ω Z φ hPres hCard hij _ c hDetect

end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.eventually_finite_of_corner_roots
