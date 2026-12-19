module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRModule
import Mathlib.Tactic

/-! Binary-basis covariance alone extends to every binary column and
every invertible binary matrix. This uses the original selected signs,
without the stronger good-code hypothesis at arbitrary ring coefficients. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialSelectedBinaryEquivariance

open Filter Matrix Finset CenterSignRounding BinaryAdaptedCoordinates
open BinaryLinearElementary BinarySpanTransport TracialCenterInvariantL2
open TracialUnitaryQuotient TracialCenterSignModule CorrectedCodeMatrixAction
open CorrectedCodeLinearFamily TracialInvariantSignCorrection Matrix.SpecialLinearGroup
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (d : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (d i)))
local notation "S" => Signs d Ω Z
local notation "M" => SignModule d (Ω : Filter ℕ) Z
local notation "V" => Columns (I := I)
variable (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) d)
variable (hPres : PreservesSigns (G := elementary I A) d Ω Z φ)
local notation "act" => TracialBLRModule.action d Ω Z φ hPres

def binaryWord (z : I → S) (v : V) : S :=
  (extend (fun i => Additive.ofMul (z i)) v).toMul

omit [DecidableEq I] in
theorem binaryWord_eq_prod (z : I → S) (v : V) :
    binaryWord d Ω Z z v = ∏ i, (if v i = 0 then 1 else z i) := by
  classical
  rw [binaryWord, extend_def]
  have direct (i : I) : (v i • Additive.ofMul (z i) : M).toMul =
      if v i = 0 then 1 else z i := by
    by_cases h : v i = 0
    · rw [h, zero_smul, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h, binary_eq_one_of_ne_zero _ h, one_smul]
      rfl
  have hs (s : Finset I) :
      (∑ i ∈ s, (v i • Additive.ofMul (z i) : M)).toMul =
        ∏ i ∈ s, (if v i = 0 then 1 else z i) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih, ← direct i]
      rfl
  exact hs univ

theorem binarySL_equivariant_of_basis (u : I → M)
    (hu : ∀ i j k (hij : i ≠ j),
      act (root i j hij 1) (u k) = if j = k then u k + u i else u k)
    (L : SpecialLinearGroup I (ZMod 2)) (v : V) :
    act (binarySL L) (extend u v) = extend u (L.toLin' v) := by
  let P (Q : SpecialLinearGroup I (ZMod 2)) : Prop :=
    ∀ w : V, act (binarySL Q) (extend u w) = extend u (Q.toLin' w)
  have hOne : P 1 := by
    intro w
    rw [map_one, map_one, map_one]
    rfl
  have hMul (Q R : SpecialLinearGroup I (ZMod 2)) (hQ : P Q) (hR : P R) : P (Q * R) := by
    intro w
    rw [map_mul, map_mul, map_mul]
    change act (binarySL Q) (act (binarySL R) (extend u w)) =
      extend u (Q.toLin' (R.toLin' w))
    rw [hR, hQ]
  have hTrans (i j : I) (hij : i ≠ j) (b : ZMod 2) : P (transvection hij b) := by
    intro w
    by_cases hb : b = 0
    · subst b
      rw [transvection_coeff_zero]
      exact hOne w
    · rw [binary_eq_one_of_ne_zero _ hb, TracialBLRModule.binarySL_transvection, map_one,
        TracialBLRModule.toLin_transvection, one_mul]
      let F := act (root i j hij 1)
      have heq : (∑ k ∈ univ.erase j, F (w k • u k)) =
          ∑ k ∈ univ.erase j, w k • u k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [map_smul, show F (u k) = u k from
          (hu i j k hij).trans (ite_eq_right (Finset.mem_erase.mp hk).1.symm)]
      change F (extend u w) = _
      rw [extend_split u w j, map_add, map_sum, heq, map_smul,
        show F (u j) = u j + u i from (hu i j j hij).trans (ite_eq_left rfl),
        smul_add, extend_update, extend_split u w j, add_assoc]
  have hList (L : List (TransvectionStruct I (ZMod 2))) :
      P (L.map TransvectionStruct.toSpecialLinearGroup).prod := by
    induction L with
    | nil => exact hOne
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, t.toSpecialLinearGroup_def]
      exact hMul _ _ (hTrans t.i t.j t.hij t.c) ih
  obtain ⟨L₁, L₂, diagonal, hd, hL⟩ := exists_list_transvec_mul_diagonal_mul_list_transvec L
  have hd1 (i : I) : diagonal i = 1 := binary_eq_one_of_ne_zero _ (diagonal_neZero diagonal hd i)
  have hDiag : Matrix.SpecialLinearGroup.mk (Matrix.diagonal diagonal) hd = 1 := by
    apply Subtype.ext
    simp [show diagonal = fun _ => 1 from funext hd1]
  have h : P L := by
    rw [hL, hDiag, mul_one]
    exact hMul _ _ (hList L₁) (hList L₂)
  exact h v

theorem binaryWord_covariant (z : I → S)
    (hz : ∀ i j k (hij : i ≠ j),
      φ (root i j hij 1) * (z k).val * (φ (root i j hij 1))⁻¹ =
        if j = k then (z k).val * (z i).val else (z k).val)
    (L : SpecialLinearGroup I (ZMod 2)) (v : V) :
    conjugateSign d Ω Z φ hPres (binarySL L) (binaryWord d Ω Z z v) =
      binaryWord d Ω Z z (L.toLin' v) := by
  let u : I → M := fun i => Additive.ofMul (z i)
  have hu (i j k : I) (hij : i ≠ j) :
      act (root i j hij 1) (u k) = if j = k then u k + u i else u k := by
    by_cases hh : j = k
    · rw [ite_eq_left hh]
      apply Subtype.ext
      change φ (root i j hij 1) * (z k).val * (φ (root i j hij 1))⁻¹ =
        (z k).val * (z i).val
      exact (hz i j k hij).trans (ite_eq_left hh)
    · rw [ite_eq_right hh]
      apply Subtype.ext
      change φ (root i j hij 1) * (z k).val * (φ (root i j hij 1))⁻¹ = (z k).val
      exact (hz i j k hij).trans (ite_eq_right hh)
  have h := congrArg Additive.toMul
    (binarySL_equivariant_of_basis d Ω Z φ hPres u hu L v)
  exact h

end Papers.LowTotalDegree.BCSHalting.TracialSelectedBinaryEquivariance
