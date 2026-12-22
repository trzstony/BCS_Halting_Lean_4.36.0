module

public import Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign
public import Papers.LowTotalDegree.ExtendedBlockPreparation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A classical odd-triple estimate supplies exactly the R = 3 block hypothesis. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def even (S : Finset X) (f : X → ZMod 2) : Prop := ∑ x ∈ S, f x = 0

open Classical in
noncomputable def oddRate (D : Design X) (f : X → ZMod 2) : ℝ :=
  ∑ S, D.mass S * (if even S f then 0 else 1)

open Classical in
omit [Fintype X] [DecidableEq X] in
/-- On a triple two different legal answers cannot differ in one position. -/
theorem even_agreement {S : Finset X} (hS : S.card = 3)
    {g f : X → ZMod 2} (hg : even S g) (hf : even S f) (hd : ∃ x ∈ S, g x ≠ f x) :
    ((S.filter fun x => g x = f x).card : ℝ) ≤ (1/2) * ((S.card : ℝ) - 1) := by
  classical
  rw [hS]
  norm_num
  suffices h : (S.filter fun x => g x = f x).card ≤ 1 by exact_mod_cast h
  by_contra! ha
  have hs : (S.filter fun x => g x = f x).card +
      (S.filter fun x => g x ≠ f x).card = 3 := by
    rw [← hS]
    convert card_filter_add_card_filter_not (s := S) (fun x => g x = f x) using 1
  have hsmall : (S.filter fun x => g x ≠ f x).card ≤ 1 := by omega
  obtain ⟨x, hx, hxne⟩ := hd
  have hmem : x ∈ S.filter (fun y => g y ≠ f y) := mem_filter.mpr ⟨hx, hxne⟩
  have he : ∀ y ∈ S.erase x, g y = f y := by
    intro y hy
    by_contra! hn
    have heq := card_le_one.mp hsmall y
      (mem_filter.mpr ⟨mem_of_mem_erase hy, hn⟩) x hmem
    exact (ne_of_mem_erase hy) heq
  have hsumeq : (∑ y ∈ S.erase x, g y) = ∑ y ∈ S.erase x, f y := sum_congr rfl he
  unfold even at hg hf
  rw [← sum_erase_add S g hx, hsumeq] at hg
  rw [← sum_erase_add S f hx] at hf
  exact hxne (add_left_cancel (hg.trans hf.symm))

open Classical in
omit [Fintype X] [DecidableEq X] in
theorem odd_indicator_le_distance (S : Finset X) (hS : S.card = 3)
    (f g : X → ZMod 2) (hg : even S g) :
    (if even S f then (0 : ℝ) else 1) ≤
      3 * (((S.filter fun x => g x ≠ f x).card : ℝ) / S.card) := by
  rw [hS]
  by_cases hp : even S f
  · rw [ite_eq_left hp]
    positivity
  · rw [ite_eq_right hp]
    have h : (S.filter fun x => g x ≠ f x).Nonempty := by
      by_contra! h
      have hh (x) (hx : x ∈ S) : f x = g x := by
        by_contra! hn
        have hm : x ∈ S.filter (fun x => g x ≠ f x) := mem_filter.mpr ⟨hx, Ne.symm hn⟩
        simp [h] at hm
      exact hp ((sum_congr rfl hh).trans hg)
    have hh : (1 : ℝ) ≤ (S.filter fun x => g x ≠ f x).card := by
      exact_mod_cast h.card_pos
    linarith

open Classical in
theorem block_hyp_of_oddRate (D : Design X) (hn : 2 ≤ Fintype.card X)
    (code : Finset (X → ZMod 2)) (hc : code.Nonempty)
    (hcode : ∀ S, D.mass S ≠ 0 → ∀ f ∈ code, even S f)
    (happrox : ∀ f, ∃ a ∈ code,
      ((univ.filter fun x => a x ≠ f x).card : ℝ) / Fintype.card X ≤ oddRate D f) :
    ExtendedBlock.Hyp code even D.mass (1/2) 3 where
  pair := D.pairLaw hn
  nonempty := hc
  containsCode := hcode
  chi_nonneg := by norm_num
  chi_le := le_rfl
  agree S h g f hg hf hd := by
    obtain ⟨a, b, hab, rfl⟩ := D.exists_pair_of_mass_ne_zero h
    exact even_agreement (D.card a b hab) hg hf hd
  one_le_R := by norm_num
  classical := by
    intro g hg f
    obtain ⟨a, ha, happrox⟩ := happrox f
    refine ⟨a, ha, happrox.trans ?_⟩
    rw [oddRate, Finset.mul_sum]
    apply sum_le_sum
    intro S _
    by_cases h : D.mass S = 0
    · simp [h]
    obtain ⟨x, y, hxy, rfl⟩ := D.exists_pair_of_mass_ne_zero h
    simpa only [mul_left_comm (3 : ℝ)] using
      mul_le_mul_of_nonneg_left (odd_indicator_le_distance _ (D.card x y hxy) f
        (g (D.block x y)) (hg _ h)) (D.mass_nonneg hn _)

end Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign
