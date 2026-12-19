module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseGeometry
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Exact combinatorics of weight slices and their one-coordinate splits. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset
open scoped BigOperators

variable {k h : ℕ}

def vectorOfSupport (s : Finset (Fin k)) : Binary k := fun i => if i ∈ s then 1 else 0

theorem support_vectorOfSupport (s : Finset (Fin k)) : support (vectorOfSupport s) = s := by
  ext i
  rw [mem_support]
  by_cases hi : i ∈ s <;> simp [vectorOfSupport, hi]

theorem vectorOfSupport_support (v : Binary k) : vectorOfSupport (support v) = v := by
  funext i
  by_cases hi : i ∈ support v
  · simp only [vectorOfSupport, ite_eq_left hi, bit_eq_one_of_ne_zero (mem_support.mp hi)]
  · have hz : v i = 0 := by simpa only [mem_support, not_not] using hi
    simp only [vectorOfSupport, ite_eq_right hi, hz]

abbrev weightSlice (k h : ℕ) := {v : Binary k // weight v = h}


def weightSliceEquiv : weightSlice k h ≃ ↑((univ : Finset (Fin k)).powersetCard h) where
  toFun v := ⟨support v.val, mem_powersetCard.mpr ⟨subset_univ _, v.property⟩⟩
  invFun s := ⟨vectorOfSupport s.val, by
    rw [weight, support_vectorOfSupport]
    exact (mem_powersetCard.mp s.property).2⟩
  left_inv v := Subtype.ext (vectorOfSupport_support v.val)
  right_inv s := Subtype.ext (support_vectorOfSupport s.val)

theorem weightSlice_card : Fintype.card (weightSlice k h) = k.choose h := by
  classical
  rw [Fintype.card_congr weightSliceEquiv, Fintype.card_coe, card_powersetCard, card_univ,
    Fintype.card_fin]

theorem weightSlice_nonempty (hh : h ≤ k) : Nonempty (weightSlice k h) :=
  Fintype.card_pos_iff.mp (weightSlice_card.trans_gt (Nat.choose_pos hh))

abbrev supportIndex (v : Binary k) := {i : Fin k // i ∈ support v}


theorem supportIndex_card (v : Binary k) : Fintype.card (supportIndex v) = weight v := by
  let e : supportIndex v ≃ ↑(support v) := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_coe, weight]

abbrev nonsupportIndex (v : Binary k) := {i : Fin k // i ∉ support v}


theorem nonsupportIndex_card (v : Binary k) : Fintype.card (nonsupportIndex v) = k - weight v := by
  let e : nonsupportIndex v ≃ ↑((support v)ᶜ) :=
    (Equiv.refl (Fin k)).subtypeEquiv (fun _ => mem_compl.symm)
  rw [Fintype.card_congr e, Fintype.card_coe, card_compl, weight, Fintype.card_fin]

/-- All potential splits are sampled with equal weight. -/
abbrev splitIndex (k h : ℕ) := Σ v : weightSlice k h, supportIndex v.val

theorem support_add_basis (v : Binary k) (i : Fin k) (hn : i ∉ support v) :
    support (v + standard i) = insert i (support v) := by
  ext j
  by_cases hji : j = i
  · subst j
    have hz : v i = 0 := by simpa only [mem_support, not_not] using hn
    simp [mem_support, Pi.add_apply, hz]
  · simp [mem_support, Pi.add_apply, standard_apply_other hji, hji]

theorem weight_add_basis (v : Binary k) (i : Fin k) (hn : i ∉ support v) :
    weight (v + standard i) = weight v + 1 := by
  rw [weight, support_add_basis _ _ hn, card_insert_of_notMem hn, weight]

private theorem subidx_heq {p q : Fin k → Prop} (hpq : p = q)
    (i : Subtype p) (j : Subtype q) (h : i.val = j.val) : i ≍ j := by
  subst q
  exact heq_of_eq (Subtype.ext h)

/-- Delete the distinguished coordinate, remembering where to put it back. -/
def splitDeleteEquiv (hh : 1 ≤ h) :
    splitIndex k h ≃ (Σ w : weightSlice k (h - 1), nonsupportIndex w.val) where
  toFun x := ⟨⟨x.1.val + standard x.2.val,
      (weight_split _ _ x.2.property).trans (congrArg (· - 1) x.1.property)⟩,
      ⟨x.2.val, by rw [support_split _ _ x.2.property]; exact notMem_erase _ _⟩⟩
  invFun y := ⟨⟨y.1.val + standard y.2.val, by
      rw [weight_add_basis _ _ y.2.property, y.1.property]; omega⟩,
      ⟨y.2.val, by rw [support_add_basis _ _ y.2.property]; exact mem_insert_self _ _⟩⟩
  left_inv x := by
    have hv : x.1.val + standard x.2.val + standard x.2.val = x.1.val := by
      have hz : standard x.2.val + standard x.2.val = 0 := by
        funext i
        exact bit_add_self _
      rw [add_assoc, hz, add_zero]
    apply Sigma.ext (Subtype.ext hv)
    exact subidx_heq (congrArg (fun v : Binary k => fun i => i ∈ support v) hv) _ _ rfl
  right_inv y := by
    have hv : y.1.val + standard y.2.val + standard y.2.val = y.1.val := by
      have hz : standard y.2.val + standard y.2.val = 0 := by
        funext i
        exact bit_add_self _
      rw [add_assoc, hz, add_zero]
    apply Sigma.ext (Subtype.ext hv)
    exact subidx_heq (congrArg (fun v : Binary k => fun i => i ∉ support v) hv) _ _ rfl

private theorem expect_sigma_uniform {A : Type} [Fintype A] {B : A → Type}
    [∀ a, Fintype (B a)] (n : ℕ) (hn : n ≠ 0) (hc : ∀ a, Fintype.card (B a) = n)
    (f : A → ℝ) : (𝔼 x : Σ a, B a, f x.1) = 𝔼 a : A, f a := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.sum_sigma, Fintype.card_sigma]
  simp_rw [sum_const, card_univ, hc, nsmul_eq_mul, ← mul_sum]
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
  have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  change (n : ℝ) * (∑ i, f i) / ((Fintype.card A : ℝ) * (n : ℝ)) = _
  rw [mul_comm (Fintype.card A : ℝ), mul_div_mul_left _ _ hnn]

set_option maxHeartbeats 500000 in
-- The dependent Fintype for supported coordinates requires unfolding subtype instances.
/-- The original vector in a uniform split is uniformly distributed
on the weight-h slice. -/
theorem split_original_uniform (hh : 1 ≤ h) (f : weightSlice k h → ℝ) :
    (𝔼 x : splitIndex k h, f x.1) = 𝔼 v : weightSlice k h, f v :=
  expect_sigma_uniform (A := weightSlice k h) (B := fun v => supportIndex v.val)
    h (Nat.ne_of_gt hh) (fun x => (supportIndex_card x.val).trans x.property) f

/-- The weight-(h−1) summand of a uniform split is marginally uniform. -/
theorem split_remainder_uniform (hh : 1 ≤ h) (hk : h ≤ k)
    (f : weightSlice k (h - 1) → ℝ) :
    (𝔼 x : splitIndex k h, f ((splitDeleteEquiv hh) x).1) =
      𝔼 r : weightSlice k (h - 1), f r := by
  calc
    _ = (𝔼 t : Σ r : weightSlice k (h - 1), nonsupportIndex r.val, f t.1) :=
      Fintype.expect_equiv (splitDeleteEquiv hh) _ _ (fun _ => rfl)
    _ = _ := ?_
  apply expect_sigma_uniform (k - (h - 1)) (by omega)
  intro r
  rw [nonsupportIndex_card, r.property]

def coordinatePermute (e : Equiv.Perm (Fin k)) (v : Binary k) : Binary k := v ∘ e.symm

theorem support_coordinatePermute (e : Equiv.Perm (Fin k)) (v : Binary k) :
    support (coordinatePermute e v) = (support v).map e.toEmbedding := by
  ext i
  rw [mem_support, mem_map]
  constructor
  · intro hi
    exact ⟨e.symm i, mem_support.mpr hi, e.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    change v (e.symm (e j)) ≠ 0
    rw [e.symm_apply_apply]
    exact mem_support.mp hj

theorem weight_coordinatePermute (e : Equiv.Perm (Fin k)) (v : Binary k) :
    weight (coordinatePermute e v) = weight v := by
  rw [weight, support_coordinatePermute, card_map, weight]

def weightSlicePermute (e : Equiv.Perm (Fin k)) : weightSlice k h ≃ weightSlice k h where
  toFun v := ⟨coordinatePermute e v.val, (weight_coordinatePermute e v.val).trans v.property⟩
  invFun v := ⟨coordinatePermute e.symm v.val,
    (weight_coordinatePermute e.symm v.val).trans v.property⟩
  left_inv v := Subtype.ext (funext fun i => by simp [coordinatePermute])
  right_inv v := Subtype.ext (funext fun i => by simp [coordinatePermute])

abbrev containingIndex (k h : ℕ) (i : Fin k) := {v : weightSlice k h // i ∈ support v.val}


def containingEquiv (i j : Fin k) : containingIndex k h i ≃ containingIndex k h j := by
  classical
  let e := Equiv.swap i j
  have h₁ : ∀ v : weightSlice k h, j ∈ support (weightSlicePermute e v).val ↔ i ∈ support v.val :=
    fun v => by
      change j ∈ support (coordinatePermute e v.val) ↔ i ∈ support v.val
      simp only [mem_support, coordinatePermute, Function.comp_apply, e, Equiv.symm_swap,
        Equiv.swap_apply_right]
  exact (weightSlicePermute e).subtypeEquiv (fun v => (h₁ v).symm)

def splitBasisEquiv : splitIndex k h ≃ (Σ i : Fin k, containingIndex k h i) where
  toFun x := ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
  invFun x := ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The singled-out coordinate of a uniform split is marginally uniform
on the standard basis, including all dimensions and all weights h≥1. -/
theorem split_basis_uniform (hh : 1 ≤ h) (hk : h ≤ k) (f : Fin k → ℝ) :
    (𝔼 x : splitIndex k h, f x.2.val) = 𝔼 i : Fin k, f i := by
  calc
    _ = (𝔼 t : Σ i : Fin k, containingIndex k h i, f t.1) :=
      Fintype.expect_equiv splitBasisEquiv _ _ (fun _ => rfl)
    _ = _ := ?_
  obtain ⟨v⟩ := weightSlice_nonempty hk
  have hs : (support v.val).Nonempty := by
    apply card_pos.mp
    rwa [← weight, v.property]
  obtain ⟨i, hi⟩ := hs
  have hpos : 0 < Fintype.card (containingIndex k h i) :=
    Fintype.card_pos_iff.mpr ⟨⟨v, hi⟩⟩
  apply expect_sigma_uniform _ (Nat.ne_of_gt hpos)
  intro j
  exact Fintype.card_congr (containingEquiv j i)

end Papers.LowTotalDegree.BCSHalting.CVYBase
