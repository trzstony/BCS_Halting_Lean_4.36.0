module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

/-! Finite binary cylinders for mutually commuting involutions
on a real Hilbert space. The joint-component decomposition and
orthogonality are proved by explicit positive and negative halves,
so no operator spectral measure is needed at this finite stage. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovCylinder

open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def sign (b : Bool) : ℝ := if b then -1 else 1

def signedHalf (E : H ≃ₗᵢ[ℝ] H) (b : Bool) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ H + sign b • E.toLinearIsometry.toContinuousLinearMap)

theorem signedHalf_apply (E : H ≃ₗᵢ[ℝ] H) (b : Bool) (x : H) :
    signedHalf E b x = (1 / 2 : ℝ) • (x + sign b • E x) := rfl

theorem signedHalf_sum (E : H ≃ₗᵢ[ℝ] H) (x : H) :
    signedHalf E false x + signedHalf E true x = x := by
  simp only [signedHalf_apply, sign, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  module

theorem signedHalf_eigen (E : H ≃ₗᵢ[ℝ] H) (b : Bool) (hE : Function.Involutive E) (x : H) :
    E (signedHalf E b x) = sign b • signedHalf E b x := by
  have hEx : E (E x) = x := hE x
  cases b <;> simp only [signedHalf_apply, sign, Bool.false_eq_true, ↓reduceIte, one_smul,
    neg_one_smul, map_smul, map_add, map_neg, hEx] <;> module

theorem signedHalf_commute (E F : H ≃ₗᵢ[ℝ] H) (b : Bool)
    (h : ∀ x, E (F x) = F (E x)) (x : H) :
    E (signedHalf F b x) = signedHalf F b (E x) := by
  rw [signedHalf_apply, signedHalf_apply, map_smul, map_add, map_smul, h]

def component : {n : ℕ} → (Fin n → (H ≃ₗᵢ[ℝ] H)) → (Fin n → Bool) → H → H
  | 0, _, _, x => x
  | n + 1, E, r, x => signedHalf (E 0) (r 0) (component (fun j : Fin n => E j.succ)
      (fun j => r j.succ) x)

theorem component_eigen {n : ℕ} (E : Fin n → (H ≃ₗᵢ[ℝ] H))
    (hI : ∀ j, Function.Involutive (E j)) (hC : ∀ i j x, E i (E j x) = E j (E i x))
    (r : Fin n → Bool) (x : H) (i : Fin n) :
    E i (component E r x) = sign (r i) • component E r x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact signedHalf_eigen (E 0) (r 0) (hI 0) _
    · change E j.succ (signedHalf (E 0) (r 0) (component _ _ x)) = _
      rw [signedHalf_commute _ _ _ (hC _ _)]
      rw [ih (fun k : Fin n => E k.succ) (fun k => hI k.succ)
        (fun k l => hC k.succ l.succ) (fun k => r k.succ) j, map_smul]
      rfl

theorem sum_components {n : ℕ} (E : Fin n → (H ≃ₗᵢ[ℝ] H)) (x : H) :
    (∑ r : Fin n → Bool, component E r x) = x := by
  classical
  induction n with
  | zero =>
    have : Unique (Fin 0 → Bool) := uniqueOfSubsingleton (fun i => Fin.elim0 i)
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    let P := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    rw [← Equiv.sum_comp P (fun r => component E r x), Fintype.sum_prod_type]
    have he : (∑ b : Bool, ∑ r : Fin n → Bool,
        component E (P (b, r)) x) =
        (∑ b : Bool, signedHalf (E 0) b
          (∑ r : Fin n → Bool, component (fun j => E j.succ) r x)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun r _ => rfl)
    rw [he, ih, Fintype.sum_bool]
    rw [add_comm, signedHalf_sum]

theorem components_orthogonal {n : ℕ} (E : Fin n → (H ≃ₗᵢ[ℝ] H))
    (hI : ∀ j, Function.Involutive (E j)) (hC : ∀ i j x, E i (E j x) = E j (E i x))
    (r s : Fin n → Bool) (h : r ≠ s) (v w : H) :
    ⟪component E r v, component E s w⟫_ℝ = 0 := by
  classical
  have hn : ∃ j, r j ≠ s j := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨j, hj⟩ := hn
  have he := LinearIsometryEquiv.inner_map_map (E j) (component E r v) (component E s w)
  rw [component_eigen E hI hC, component_eigen E hI hC,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at he
  have hs : sign (r j) * sign (s j) = -1 := by
    cases hr : r j <;> cases hs : s j <;> simp_all [sign]
  rw [hs] at he
  linarith only [he]

theorem sum_components_norm_sq {n : ℕ} (E : Fin n → (H ≃ₗᵢ[ℝ] H))
    (hI : ∀ j, Function.Involutive (E j)) (hC : ∀ i j x, E i (E j x) = E j (E i x)) (x : H) :
    ∑ r : Fin n → Bool, ‖component E r x‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  conv_rhs => rw [← sum_components E x, ← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro r _
  rw [inner_sum, Finset.sum_eq_single r]
  · exact (real_inner_self_eq_norm_sq _).symm
  · intro s _ hs
    exact components_orthogonal E hI hC r s hs.symm _ _
  · exact fun h => (h (Finset.mem_univ r)).elim

end Papers.LowTotalDegree.BCSHalting.EJKassabovCylinder
