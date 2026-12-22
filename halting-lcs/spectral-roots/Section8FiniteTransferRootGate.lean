import Section8FiniteTransfer
import Section8FiniteTransferTiling
import Section8FiniteTransferReps

/-! Step 10 starts from the genuine selected-corner root tuple. Gate
relations and relator killing are used as identities of its limit roots;
nontriviality is witnessed by the changed sign of Step 9. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8FiniteTransferRootGate

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix CenterSignRounding RootSystem AbstractBinarySpanAngle AbstractColumnStabilizer
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterSignModule
open TracialInvariantSignCorrection TracialFiniteCodeLists
open CorrectedCodeRootAction FiniteClassModule
open Section8FiniteTransfer Section8FiniteTransferTiling HaltingLCS.DesignatedCorner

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

omit [DecidableEq I] in
theorem root_identity_kills (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
    (a : A) (h : φ (root i j hij a) = 1) : representation (R[hCard]) a = 0 := by
  apply representation_kill (R[hCard]) (i := i) (j := j) a hij
  intro x
  change Section8RootModuleReuse.actionRoot (A := A) ρ i j a x = x
  rw [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij]
  apply Subtype.ext
  change φ (root i j hij a) * x.toMul.val * (φ (root i j hij a))⁻¹ = x.toMul.val
  rw [h,one_mul,inv_one,mul_one]

omit [DecidableEq I] in
/-- Formal coefficient labels can differ; only their root images
need to agree in the selected-corner action. -/
theorem root_image_equiv (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
    (a b : A) (h : φ (root i j hij a) = φ (root i j hij b)) :
    representation (R[hCard]) a = representation (R[hCard]) b := by
  have hZero : φ (root i j hij (a-b)) = 1 := by
    rw [sub_eq_add_neg, root_add, map_mul, ← root_inv, map_inv, h, mul_inv_cancel]
  have hz := root_identity_kills dim Ω Z φ hPres hCard hij (a-b) hZero
  rwa [map_sub,sub_eq_zero] at hz

omit [DecidableEq I] in
theorem changed_sign_detects (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
    (a : A) (c : code (R[hCard]))
    (h : Cj (root i j hij a) ((evaluate (R[hCard]) j c).toMul) ≠
      (evaluate (R[hCard]) j c).toMul) :
    representation (R[hCard]) a ≠ 0 := by
  apply representation_detect (R[hCard]) (i := i) (j := j) a c hij
  intro he
  apply h
  change Section8RootModuleReuse.actionRoot (A := A) ρ i j a (c.val j) = c.val j at he
  rw [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij] at he
  exact congrArg Additive.toMul he

variable (T : ℕ → Wang.TileSet)
variable (W : ∀ n, Submodule (ZMod 2) (Free (TilingGenerator (T n).length)))
variable (hOne : ∀ n, (1 : Free (TilingGenerator (T n).length)) ∈ W n)
variable [∀ n, One (W n)]

variable (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
variable (L : Coefficients (A := A) (dim := dim) (Ω := Ω) (φ := φ) (fun n => W n) i j hij)
variable (P : Transport dim Ω φ i j B)
include P in
set_option maxHeartbeats 2500000 in
theorem eventually_periodic_of_corner_roots
    (D : TracialFiniteCodeLists.Spec dim Ω Z (code (R[hCard])))
    (hD : D.code = readAt (I := I) (A := A) dim Ω Z φ hPres hCard i)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (mark : ∀ n, Finset (Fin (T n).length))
    (hOnes : ∀ n, (1 : W n) = ⟨1,hOne n⟩)
    (hRel : ∀ n p, p ∈ tilingRelators (T n) → GateSupported (W n) p)
    (hMark : ∀ n, GateSupported (W n) (markExpression (mark n)))
    (hGate : ∀ g : ∀ n, Option (ProductGate (W n)),
        φ (root i j hij (L.limit (fun n => (g n).elim 0 (output (W n))))) =
          φ (root i j hij
            (L.limit (fun n => (g n).elim 0 (left (W n))) *
             L.limit (fun n => (g n).elim 0 (right (W n))))))
    (hKill : ∀ p : ∀ n, Option {p // p ∈ tilingRelators (T n)},
      φ (root i j hij (L.limit (relLabel T W p))) = 1)
    (c : code (R[hCard]))
    (hDetect : Cj (root i j hij (L.limit (markedLabel T W mark))) ((evaluate (R[hCard]) j c).toMul) ≠
      (evaluate (R[hCard]) j c).toMul) :
    ∀ᶠ n in (Ω : Filter ℕ), HasDesignatedPeriodicTiling (T n) (mark n) := by
  let U := opTransfer (B := B) (dim := dim) (Ω := Ω) (J := J) (Z := Z)
    (φ := φ) (hPres := hPres) hCard hij L P D hD hd
  refine Section8FiniteTransferTiling.eventually_periodic (l := (Ω : Filter ℕ)) (S := fun n => D.low n)
    (C := code (R[hCard])) (D.data hd) (D.additiveTransfer hd) T W hOne U mark hOnes hRel hMark ?_ ?_ ?_
  · intro g
    change representation (R[hCard]) (L.limit (fun n => (g n).elim 0 (output (W n)))) =
      representation (R[hCard]) (L.limit (fun n => (g n).elim 0 (left (W n)))) *
      representation (R[hCard]) (L.limit (fun n => (g n).elim 0 (right (W n))))
    rw [← map_mul]
    exact root_image_equiv dim Ω Z φ hPres hCard hij _ _ (hGate g)
  · intro p
    exact root_identity_kills dim Ω Z φ hPres hCard hij _ (hKill p)
  · exact changed_sign_detects dim Ω Z φ hPres hCard hij _ c hDetect

end HaltingLCS.SpectralRoots.Section8FiniteTransferRootGate
