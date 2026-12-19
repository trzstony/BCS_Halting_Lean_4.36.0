module

public import Papers.LowTotalDegree.GridCMSConflict
import Mathlib.Tactic

/-! Inconsistency-degree cover and cardinal interpolation threshold for CMS. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F S : Type} [Fintype D] [Fintype F]

open scoped Classical in
noncomputable def planeHeavy (g : GridPlane D F → (D → F) → S) (d : ℕ) :
    Finset (GridPlane D F) :=
  univ.filter (fun h => (Fintype.card D - 2) * d ≤ 2 * planeDegree g h)

open scoped Classical in
noncomputable def planeLight (g : GridPlane D F → (D → F) → S) (d : ℕ) :
    Finset (GridPlane D F) :=
  univ.filter (fun h => 2 * planeDegree g h < (Fintype.card D - 2) * d)

open scoped Classical in
theorem planeLight_independent (g : GridPlane D F → (D → F) → S) (d : ℕ)
    (hgraph : ∀ h k, planeConflict g h k →
      (Fintype.card D - 2) * d ≤ planeDegree g h + planeDegree g k) :
    ∀ h ∈ planeLight g d, ∀ k ∈ planeLight g d, ¬ planeConflict g h k := by
  intro h hh k hk he
  have h₁ := (mem_filter.mp hh).2
  have h₂ := (mem_filter.mp hk).2
  have h₃ := hgraph h k he
  omega

open scoped Classical in
theorem planeHeavy_card_bound (g : GridPlane D F → (D → F) → S) (d : ℕ) :
    (planeHeavy g d).card * ((Fintype.card D - 2) * d) ≤ 2 * ∑ h, planeDegree g h := by
  let V := planeHeavy g d
  have hv (h : GridPlane D F) (hh : h ∈ V) :
      (Fintype.card D - 2) * d ≤ 2 * planeDegree g h := (mem_filter.mp hh).2
  calc
    _ = ∑ _h ∈ V, (Fintype.card D - 2) * d := by simp [V]
    _ ≤ ∑ h ∈ V, 2 * planeDegree g h := sum_le_sum hv
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _ => Nat.zero_le _)

open scoped Classical in
theorem planeLight_card_add_heavy (g : GridPlane D F → (D → F) → S) (d : ℕ) :
    (planeLight g d).card + (planeHeavy g d).card = Fintype.card D * Fintype.card F := by
  unfold planeLight planeHeavy
  rw [show (univ.filter (fun h => (Fintype.card D - 2) * d ≤ 2 * planeDegree g h)) =
      univ.filter (fun h => ¬2 * planeDegree g h < (Fintype.card D - 2) * d) by congr 1; ext; simp,
    card_filter_add_card_filter_not, card_univ, Fintype.card_prod]

open scoped Classical in
noncomputable def planeFiber (I : Finset (GridPlane D F)) (i : D) : Finset F :=
  univ.filter (fun a => (i,a) ∈ I)

open scoped Classical in
theorem planeFiber_card_sum (I : Finset (GridPlane D F)) :
    (∑ i, (planeFiber I i).card) = I.card := by
  let W := univ.sigma (planeFiber I)
  let e : Sigma (fun _ : D => F) ↪ D × F :=
    ⟨fun t => (t.1,t.2), fun ⟨i,a⟩ ⟨j,b⟩ h => by cases h; rfl⟩
  have hmap : W.map e = I := by
    ext ⟨i,a⟩
    constructor
    · rintro hh
      obtain ⟨⟨j,b⟩, hm, hj⟩ := mem_map.mp hh
      have hh' := (mem_filter.mp (mem_sigma.mp hm).2).2
      change (j,b) = (i,a) at hj
      simpa only [hj] using hh'
    · intro hh
      exact mem_map.mpr ⟨⟨i,a⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hh⟩⟩, rfl⟩
  calc
    (∑ i, (planeFiber I i).card) = W.card := (card_sigma _ _).symm
    _ = (W.map e).card := (card_map _).symm
    _ = I.card := congrArg Finset.card hmap

set_option maxHeartbeats 300000 in
-- If at most one direction were dense, the exact cardinal bound would be exceeded.
open scoped Classical in
theorem planeFiber_two_large [Nonempty D] (I : Finset (GridPlane D F)) {d : ℕ}
    (hI : (Fintype.card D - 1) * (Fintype.card F - d) + Fintype.card F < I.card) :
    ∃ p q : D, p ≠ q ∧ Fintype.card F - d < (planeFiber I p).card ∧
      Fintype.card F - d < (planeFiber I q).card := by
  by_contra! hc
  let n := Fintype.card F
  let p := if h : ∃ i : D, n - d < (planeFiber I i).card then Classical.choose h
    else Classical.choice (inferInstance : Nonempty D)
  have hsmall (i : D) (hi : i ≠ p) : (planeFiber I i).card ≤ n - d := by
    by_cases h : ∃ i : D, n - d < (planeFiber I i).card
    · have hp : n - d < (planeFiber I p).card := by
        simpa only [p, dite_eq_left h] using Classical.choose_spec h
      exact hc p i (Ne.symm hi) hp
    · exact le_of_not_gt (fun hh => h ⟨i,hh⟩)
  have hlarge : (planeFiber I p).card ≤ n := by
    exact Finset.card_le_univ _
  have hsum : I.card ≤ (Fintype.card D - 1) * (n - d) + n := calc
    _ = ∑ i ∈ univ.erase p, (planeFiber I i).card + (planeFiber I p).card := by
      rw [(sum_erase_add _ _ (mem_univ p)), planeFiber_card_sum]
    _ ≤ (∑ _i ∈ univ.erase p, (n - d)) + n :=
      add_le_add (sum_le_sum (s := (univ : Finset D).erase p)
        (fun i hi => hsmall i (mem_erase.mp hi).1)) hlarge
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ p), card_univ]
      simp only [Nat.cast_id]
  exact (not_lt_of_ge hsum) hI

end Papers.LowTotalDegree.Grid
