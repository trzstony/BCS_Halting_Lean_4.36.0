module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderEvents
import Mathlib.Tactic

/-! Finite cylinder mass is the squared norm of the exact event
projection. The zero-degree union bound is the characteristic-two
replacement for Kassabov's torus-neighborhood estimate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovEventMass

open EJKassabovCylinder EJKassabovCylinderEvents
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n : ℕ} (E : Fin n → H ≃ₗᵢ[ℝ] H)

def mass (s : Finset (Fin n → Bool)) (v : H) : ℝ :=
  ∑ r ∈ s, ‖component E r v‖ ^ 2

theorem mass_nonneg (s : Finset (Fin n → Bool)) (v : H) : 0 ≤ mass E s v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono (v : H) : Monotone (fun s => mass E s v) :=
  fun _ _ hs => Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem mass_union_le (s t : Finset (Fin n → Bool)) (v : H) :
    mass E (s ∪ t) v ≤ mass E s v + mass E t v := by
  classical
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun r => ‖component E r v‖ ^ 2)
  change mass E (s ∪ t) v + mass E (s ∩ t) v = mass E s v + mass E t v at h
  linarith only [h, mass_nonneg E (s ∩ t) v]

theorem mass_disjoint_union (s t : Finset (Fin n → Bool)) (v : H) (h : Disjoint s t) :
    mass E (s ∪ t) v = mass E s v + mass E t v :=
  Finset.sum_union h

variable (hI : ∀ i, Function.Involutive (E i))
variable (hC : ∀ i j x, E i (E j x) = E j (E i x))
include hI hC

theorem mass_eq_norm_event (s : Finset (Fin n → Bool)) (v : H) :
    letI := event_hasProjection E hI hC s
    mass E s v = ‖(event E s).starProjection v‖ ^ 2 := by
  classical
  let _ := event_hasProjection E hI hC s
  rw [event_projection E hI hC, ← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro r hr
  rw [inner_sum, Finset.sum_eq_single r]
  · exact (real_inner_self_eq_norm_sq _).symm
  · intro t _ htr
    exact components_orthogonal E hI hC r t htr.symm _ _
  · exact fun h => (h hr).elim

def flag (i : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter (fun r => r i = true)

theorem flag_sum (i : Fin n) (v : H) :
    (∑ r ∈ flag i, component E r v) = signedHalf (E i) true v := by
  have he (r : Fin n → Bool) :
      signedHalf (E i) true (component E r v) =
        if r i = true then component E r v else 0 := by
    rw [signedHalf_apply, component_eigen E hI hC]
    cases hr : r i <;> simp [sign]
    module
  calc
    _ = ∑ r : Fin n → Bool, signedHalf (E i) true (component E r v) := by
      simp_rw [he]
      rw [flag, Finset.sum_filter]
    _ = _ := by rw [← map_sum, sum_components]

theorem flag_mass_le (i : Fin n) (v : H) (δ : ℝ) (hMove : ‖E i v - v‖ ≤ δ) :
    mass E (flag i) v ≤ δ ^ 2 / 4 := by
  rw [mass_eq_norm_event E hI hC, event_projection E hI hC, flag_sum E hI hC]
  rw [signedHalf_apply]
  change ‖(1 / 2 : ℝ) • (v + (-1 : ℝ) • E i v)‖ ^ 2 ≤ _
  rw [neg_one_smul, ← sub_eq_add_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    norm_sub_rev]
  have h := pow_le_pow_left₀ (norm_nonneg _) hMove 2
  nlinarith only [h]

theorem constant_cell_mass_le (i j : Fin n) (v : H) (δ : ℝ)
    (hI' : ‖E i v - v‖ ≤ δ) (hJ' : ‖E j v - v‖ ≤ δ) :
    mass E (flag i ∪ flag j) v ≤ δ ^ 2 / 2 := by
  linarith only [mass_union_le E (flag i) (flag j) v,
    flag_mass_le E hI hC i v δ hI', flag_mass_le E hI hC j v δ hJ']

end Papers.LowTotalDegree.BCSHalting.EJKassabovEventMass
