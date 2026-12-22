module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelHonestGrid
import Mathlib.Tactic

/-! Static polynomial partial sums followed by tag interpolation. These
operations are linear in the input, and substitution at fixed coordinates
never increases total degree. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset MvPolynomial HaltingLCSKernelCode CVY
open scoped BigOperators

variable {F T : Type} [Field F] [Fintype T] {h m : ℕ}

abbrev TaggedPoly (F : Type) [Field F] (m : ℕ) := MvPolynomial (Fin ((m + m) + 1)) F

def rightUpdate (t : Fin m) (a : F) : Fin (m + m) → RowCol F m :=
  Function.update X (gridRight m t) (C a)

theorem rightUpdate_affine (t : Fin m) (a : F) (k : Fin (m + m)) :
    (rightUpdate t a k).totalDegree ≤ 1 := by
  by_cases hk : k = gridRight m t
  · subst k
    simp [rightUpdate]
  · simp [rightUpdate, Function.update_of_ne hk]

theorem eval_rightUpdate (i j : Pt F m) (t : Fin m) (a : F) :
    (fun k => eval (Fin.addCases i j) (rightUpdate t a k)) =
      Fin.addCases i (Function.update j t a) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · have hne : l.castAdd m ≠ gridRight m t := by
      intro h
      have h' := congrArg Fin.val h
      simp [gridRight] at h'
      omega
    simp [rightUpdate, Function.update_of_ne hne]
  · by_cases he : l = t
    · subst l
      simp [-Fin.natAdd_eq_addNat, rightUpdate, gridRight]
    · have hne : l.natAdd m ≠ gridRight m t := by
        intro hl
        exact he (Fin.natAdd_injective m m hl)
      simp [-Fin.natAdd_eq_addNat, rightUpdate, Function.update_of_ne hne, he]

def partialLinear (e : Fin h → F) : ℕ → (RowCol F m →ₗ[F] RowCol F m)
  | 0 => LinearMap.id
  | t + 1 => if ht : t < m then
      ∑ a : Fin h, (bind₁ (rightUpdate ⟨t, ht⟩ (e a))).toLinearMap.comp (partialLinear e t)
    else 0

theorem partialLinear_step (e : Fin h → F) (t : Fin m) (P : RowCol F m) :
    partialLinear e (t.val + 1) P =
      ∑ a : Fin h, bind₁ (rightUpdate t (e a)) (partialLinear e t.val P) := by
  simp only [partialLinear, dite_eq_left t.isLt, LinearMap.sum_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]

theorem partialLinear_degree (e : Fin h → F) (P : RowCol F m) {d : ℕ}
    (hp : P.totalDegree ≤ d) (t : ℕ) : (partialLinear e t P).totalDegree ≤ d := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    by_cases ht : t < m
    · rw [show t + 1 = (⟨t, ht⟩ : Fin m).val + 1 from rfl, partialLinear_step]
      exact totalDegree_finsetSum_le fun a _ =>
        (totalDegree_bind_affine _ (rightUpdate_affine _ _) _).trans ih
    · simp [partialLinear, ht]

theorem eval_partialLinear_step (e : Fin h → F) (t : Fin m) (P : RowCol F m)
    (i j : Pt F m) :
    eval (Fin.addCases i j) (partialLinear e (t.val + 1) P) =
      ∑ a : Fin h, eval (Fin.addCases i (Function.update j t (e a))) (partialLinear e t.val P) := by
  rw [partialLinear_step, map_sum]
  refine sum_congr rfl fun a _ => ?_
  change eval₂Hom (RingHom.id F) (Fin.addCases i j)
    (bind₁ (rightUpdate t (e a)) (partialLinear e t.val P)) = _
  rw [eval₂Hom_bind₁]
  exact congrArg (fun f => eval f (partialLinear e t.val P)) (eval_rightUpdate i j t (e a))

theorem eval_partialLinear (e : Fin h → F) (P : RowCol F m) (i : Pt F m) :
    ∀ (t : ℕ), t ≤ m → ∀ j : Pt F m,
    eval (Fin.addCases i j) (partialLinear e t P) =
      sumCoords e ((List.finRange m).take t) (fun j => eval (Fin.addCases i j) P) j := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro ht j
    have htm : t < m := by omega
    have hlen : t < (List.finRange m).length := by simpa using htm
    have htake : (List.finRange m).take (t + 1) =
        (List.finRange m).take t ++ [⟨t, htm⟩] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [show t + 1 = (⟨t, htm⟩ : Fin m).val + 1 from rfl, eval_partialLinear_step, htake,
      sumCoords_list_append]
    simp only [sumCoords]
    refine sum_congr rfl fun a _ => ?_
    exact ih (by omega) _

theorem eval_partialLinear_final (e : Fin h → F) (P : RowCol F m) (i j : Pt F m) :
    eval (Fin.addCases i j) (partialLinear e m P) = ∑ b : Grid h m, eval (Fin.addCases i (e ∘ b)) P := by
  rw [eval_partialLinear e P i m le_rfl, List.take_of_length_le (by simp), sumCoords_finRange]

def tagBasis (gamma : T → F) (t : T) : TaggedPoly F m := by
  classical
  exact ∏ u ∈ univ.erase t, C ((gamma t - gamma u)⁻¹) * (X 0 - C (gamma u))

theorem tagBasis_degree (gamma : T → F) (t : T) :
    (tagBasis (m := m) gamma t).totalDegree ≤ Fintype.card T - 1 := by
  classical
  unfold tagBasis
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ univ.erase t, (1 : ℕ) := by
      apply sum_le_sum
      intro u _
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp [card_erase_of_mem (mem_univ t)]

open scoped Classical in
theorem eval_tagBasis (gamma : T → F) (hg : Function.Injective gamma)
    (t u : T) (i j : Pt F m) :
    eval (tagged (gamma t) i j) (tagBasis gamma u) = if t = u then 1 else 0 := by
  classical
  rw [tagBasis, map_prod]
  by_cases he : t = u
  · subst u
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro v hv
    simp only [map_mul, map_sub, eval_C, eval_X, tagged, Fin.cons_zero]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hg.ne ((mem_erase.mp hv).1.symm)))
  · rw [ite_eq_right he]
    apply prod_eq_zero (mem_erase.mpr ⟨he, mem_univ _⟩)
    simp [tagged]

def tagLinear (gamma : T → F) : (T → RowCol F m) →ₗ[F] TaggedPoly F m where
  toFun := fun P => ∑ t, tagBasis gamma t * rename Fin.succ (P t)
  map_add' P Q := by
    simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
  map_smul' r P := by
    simp only [Pi.smul_apply, AlgHom.map_smul_of_tower, mul_smul_comm,
      smul_sum, RingHom.id_apply]

theorem tagLinear_degree (gamma : T → F) (P : T → RowCol F m)
    {d : ℕ} (hP : ∀ t, (P t).totalDegree ≤ d) :
    (tagLinear gamma P).totalDegree ≤ (Fintype.card T - 1) + d :=
  totalDegree_finsetSum_le fun t _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add (tagBasis_degree gamma t) ((totalDegree_rename_le _ _).trans (hP t)))

theorem eval_tagLinear (gamma : T → F) (hg : Function.Injective gamma)
    (P : T → RowCol F m) (t : T) (i j : Pt F m) :
    eval (tagged (gamma t) i j) (tagLinear gamma P) = eval (Fin.addCases i j) (P t) := by
  classical
  change eval (tagged (gamma t) i j) (∑ u, tagBasis gamma u * rename Fin.succ (P u)) = _
  simp only [map_sum, map_mul, eval_tagBasis gamma hg, eval_rename]
  rw [sum_eq_single_of_mem t (mem_univ _) (fun a _ ha => by simp [Ne.symm ha])]
  simp [tagged, Function.comp_def]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
