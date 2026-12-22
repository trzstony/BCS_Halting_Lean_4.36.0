module

public import Papers.LowTotalDegree.GridCMSOverlap
public import Papers.LowTotalDegree.GridCMSCover
import Mathlib.Tactic

/-! From overlap disagreements to the exact CMS heavy-plane estimate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F S : Type} [DecidableEq D] [Fintype D] [Fintype F] [Nonempty F]

/-- Summing over all transversal planes counts the first plane's mean
exactly n times per distinct direction. -/
theorem plane_slice_sum (h : GridPlane D F) (f : (D → F) → ℝ) :
    (∑ k : GridPlane D F, if k.1 ≠ h.1 then 𝔼 x, f (planeMeetProject h k x) else 0) =
    ((Fintype.card D - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) * 𝔼 x, f (planeProject h x) := by
  classical
  let s (i : D) := ∑ a : F, 𝔼 x, f (planeMeetProject h (i,a) x)
  have hs (i : D) (hi : i ≠ h.1) : s i = (Fintype.card F : ℝ) * 𝔼 x, f (planeProject h x) := by
    rw [plane_slice_expect h i hi f, Fintype.expect_eq_sum_div_card]
    have hp : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change _ = (Fintype.card F : ℝ) * (_ / (Fintype.card F : ℝ))
    field_simp
    rfl
  calc
    _ = ∑ i ∈ univ.erase h.1, s i := by
      have hE : (univ : Finset D).erase h.1 = univ.filter (fun i => i ≠ h.1) := by
        ext i
        simp
      rw [Fintype.sum_prod_type, hE, Finset.sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = h.1 <;> simp [hi, s]
    _ = _ := by
      calc
        (∑ i ∈ univ.erase h.1, s i) =
            ∑ _i ∈ univ.erase h.1, (Fintype.card F : ℝ) * 𝔼 x, f (planeProject h x) :=
          sum_congr rfl fun i hi => hs i (mem_erase.mp hi).1
        _ = _ := by simp [nsmul_eq_mul, mul_assoc]

noncomputable def planeError (g : GridPlane D F → (D → F) → S)
    (f : (D → F) → S) (h : GridPlane D F) : ℝ :=
  𝔼 x, mismatch (f (planeProject h x)) (g h (planeProject h x))

set_option maxHeartbeats 550000 in
-- Isolate each edge's discrepancy and symmetrize the two endpoint losses.
open scoped Classical in
theorem plane_count_contradictions {C : Set (F → S)} {τ : ℝ}
    (hτ : 0 ≤ τ) (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → τ ≤ distance f g)
    (g : GridPlane D F → (D → F) → S) (hg : planeLegal C g)
    (f : (D → F) → S) :
    (↑(∑ h, planeDegree g h) : ℝ) * τ ^ (Fintype.card D - 2) ≤
      2 * (((Fintype.card D - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ)) * ∑ h, planeError g f h := by
  let T := τ ^ (Fintype.card D - 2)
  let v (p q : GridPlane D F) := if q.1 ≠ p.1 then
    𝔼 x, mismatch (f (planeMeetProject p q x)) (g p (planeMeetProject p q x)) else 0
  have hv (p q : GridPlane D F) : 0 ≤ v p q := by
    unfold v
    split_ifs
    · exact expect_nonneg fun x _ => mismatch_nonneg _ _
    · exact le_rfl
  have hwire (p q : GridPlane D F) :
      (if planeConflict g p q then T else 0) ≤ v p q + v q p := by
    by_cases h : planeConflict g p q
    · simp only [h, ite_true, v, ite_eq_left h.1, ite_eq_left (Ne.symm h.1)]
      refine (plane_overlap_distance hτ hC g hg h).trans ?_
      rw [← expect_add_distrib]
      refine expect_le_expect fun x _ => ?_
      rw [planeMeetProject_comm (Ne.symm h.1)]
      let z := planeMeetProject p q x
      have hswap : mismatch (g p z) (f z) = mismatch (f z) (g p z) := by
        by_cases hgf : g p z = f z
        · simp [hgf]
        · rw [mismatch_of_ne hgf, mismatch_of_ne (Ne.symm hgf)]
      exact (mismatch_triangle (g p z) (f z) (g q z)).trans_eq
        (congrArg (· + mismatch (f z) (g q z)) hswap)
    · rw [ite_eq_right h]
      exact add_nonneg (hv _ _) (hv _ _)
  have hh (p : GridPlane D F) : (planeDegree g p : ℝ) * T =
      ∑ q, if planeConflict g p q then T else 0 := by
    rw [← sum_filter, sum_const]
    simp only [planeDegree, nsmul_eq_mul]
  calc
    _ = ∑ p, ∑ q, if planeConflict g p q then T else 0 := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact sum_congr rfl fun p _ => hh p
    _ ≤ ∑ p, ∑ q, (v p q + v q p) := sum_le_sum fun p _ => sum_le_sum fun q _ => hwire p q
    _ = 2 * ∑ p, ∑ q, v p q := by
      simp only [sum_add_distrib]
      rw [show (∑ p, ∑ q, v q p) = ∑ p, ∑ q, v p q from sum_comm]
      ring
    _ = _ := by
      have hV (p : GridPlane D F) : (∑ q, v p q) =
          (((Fintype.card D - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ)) * planeError g f p :=
        plane_slice_sum p (fun x => mismatch (f x) (g p x))
      simp_rw [hV]
      rw [← Finset.mul_sum, ← mul_assoc]

end Papers.LowTotalDegree.Grid
