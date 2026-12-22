module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Read a configuration from commuting partitions of a nonzero corner.
This is the finite-image extraction step, not a periodic domino reduction.
Only the translated tile idempotents, not the ambient ring, must commute. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset

variable {R S I : Type*} [Ring R] [Finite S] [Fintype I] [Nonempty I]

set_option maxHeartbeats 350000 in
-- The finite induction keeps both absorption and commutation with every translated label.
theorem finite_partition_labels (e : R) (hne : e ≠ 0) (hee : e * e = e)
    (q : S → I → R)
    (hq : ∀ s i, q s i * q s i = q s i)
    (heq : ∀ s i, q s i * e = q s i)
    (hpart : ∀ s, ∑ i, q s i = e)
    (hcomm : ∀ s t i j, Commute (q s i) (q t j)) :
    ∃ (d : R) (f : S → I), d ≠ 0 ∧ ∀ s, d * q s (f s) = d := by
  classical
  let _ := Fintype.ofFinite S
  have aux (F : Finset S) :
      ∃ (d : R) (f : S → I), d ≠ 0 ∧ d * e = d ∧
        (∀ s i, Commute d (q s i)) ∧ ∀ s ∈ F, d * q s (f s) = d := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨e, fun _ => Classical.choice inferInstance, hne, hee, ?_, by simp⟩
      intro s i
      change e * q s i = q s i * e
      rw [← hpart s]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact sum_congr rfl fun j _ => (hcomm s s j i).eq
    | @insert s F hs ih =>
      obtain ⟨d, f, hd, hde, hdc, hdf⟩ := ih
      have hpos : ∃ i, d * q s i ≠ 0 := by
        by_contra! hf
        apply hd
        rw [← hde, ← hpart s, Finset.mul_sum]
        simp [hf]
      obtain ⟨i, hi⟩ := hpos
      let f' (t : S) := if t = s then i else f t
      refine ⟨d * q s i, f', hi, ?_, ?_, ?_⟩
      · rw [mul_assoc, heq]
      · intro t j
        exact Commute.mul_left (hdc t j) (hcomm s t i j)
      · intro t ht
        rcases mem_insert.mp ht with rfl | hF
        · rw [show f' t = i by simp [f'], mul_assoc, hq]
        · have hn : t ≠ s := fun h => hs (h ▸ hF)
          rw [show f' t = f t by simp [f', hn], mul_assoc, (hcomm s t i (f t)).eq,
            ← mul_assoc, hdf t hF]
  obtain ⟨d, f, hd, _, _, hf⟩ := aux (univ : Finset S)
  exact ⟨d, f, hd, fun s => hf s (mem_univ s)⟩

theorem finite_partition_labels_avoid (e : R) (hne : e ≠ 0) (hee : e * e = e)
    (q : S → I → R)
    (hq : ∀ s i, q s i * q s i = q s i)
    (heq : ∀ s i, q s i * e = q s i)
    (hpart : ∀ s, ∑ i, q s i = e)
    (hcomm : ∀ s t i j, Commute (q s i) (q t j))
    (forbidden : S → S → I → I → Prop)
    (hz : ∀ s t i j, forbidden s t i j → q s i * q t j = 0) :
    ∃ f : S → I, ∀ s t, ¬ forbidden s t (f s) (f t) := by
  obtain ⟨d, f, hd, hf⟩ := finite_partition_labels e hne hee q hq heq hpart hcomm
  refine ⟨f, fun s t h => hd ?_⟩
  calc
    d = (d * q s (f s)) * q t (f t) := by rw [hf, hf]
    _ = 0 := by rw [mul_assoc, hz _ _ _ _ h, mul_zero]

omit [Finite S] [Fintype I] [Nonempty I] in
/-- Any legal labeling of a finite group along two commuting right steps
pulls back to a tiling of the integer plane with positive axis periods. -/
theorem periodic_label_of_finite_steps {U : Type*} [Group U] [Finite U]
    (u v : U) (huv : Commute u v) (label : U → I)
    (H V : I → I → Prop)
    (hH : ∀ a, H (label a) (label (a * u)))
    (hV : ∀ a, V (label a) (label (a * v))) :
    ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  let f (x y : ℤ) := label (u ^ x * v ^ y)
  refine ⟨f, orderOf u, orderOf v, (isOfFinOrder_of_finite u).orderOf_pos,
    (isOfFinOrder_of_finite v).orderOf_pos, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hh : u ^ (x + (1 : ℤ)) * v ^ y = (u ^ x * v ^ y) * u := by
      rw [zpow_add, zpow_one, mul_assoc, (huv.zpow_right y).eq, ← mul_assoc]
    simpa only [f, hh] using hH (u ^ x * v ^ y)
  · intro x y
    have hh : u ^ x * v ^ (y + (1 : ℤ)) = (u ^ x * v ^ y) * v := by
      rw [zpow_add, zpow_one, mul_assoc]
    simpa only [f, hh] using hV (u ^ x * v ^ y)
  · intro x y
    simp only [f, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  · intro x y
    simp only [f, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]

omit [Finite S] in
theorem periodic_label_of_corner {U : Type*} [Group U] [Finite U]
    (u v : U) (huv : Commute u v) (e : R) (hne : e ≠ 0) (hee : e * e = e)
    (q : U → I → R) (hq : ∀ s i, q s i * q s i = q s i)
    (heq : ∀ s i, q s i * e = q s i) (hpart : ∀ s, ∑ i, q s i = e)
    (hcomm : ∀ s t i j, Commute (q s i) (q t j))
    (H V : I → I → Prop)
    (hH : ∀ a i j, ¬ H i j → q a i * q (a * u) j = 0)
    (hV : ∀ a i j, ¬ V i j → q a i * q (a * v) j = 0) :
    ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  classical
  obtain ⟨d, f, hd, hf⟩ := finite_partition_labels e hne hee q hq heq hpart hcomm
  have hz (a b : U) (h : q a (f a) * q b (f b) = 0) : False := hd (calc
    d = d * q a (f a) * q b (f b) := by rw [hf, hf]
    _ = 0 := by rw [mul_assoc, h, mul_zero])
  exact periodic_label_of_finite_steps u v huv f H V
    (fun a => by_contra fun hn => hz _ _ (hH _ _ _ hn))
    (fun a => by_contra fun hn => hz _ _ (hV _ _ _ hn))

end Papers.LowTotalDegree.BCSHalting
