module

public import Papers.LowTotalDegree.GridRSRobustTwo
import Mathlib.Tactic

/-! The dimension-two coordinate sampler is exactly the uniform square. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {F S : Type} [Fintype F] [Nonempty F]

omit [Fintype F] [Nonempty F] in
def gridTwoPoint (p : F × F) : Point 2 F :=
  Fin.cases p.1 (fun _ => p.2)

omit [Fintype F] [Nonempty F] in
def gridTwoEquiv : Point 2 F ≃ F × F where
  toFun x := (x 0, x 1)
  invFun := gridTwoPoint
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

omit [Fintype F] [Nonempty F] in
theorem gridTwoPoint_axis0 (x : Point 2 F) (a : F) :
    update x 0 a = gridTwoPoint (a, x 1) := by
  funext j
  fin_cases j
  · simp [gridTwoPoint]
  · rw [update_of_ne (by decide)]
    rfl

omit [Fintype F] [Nonempty F] in
theorem gridTwoPoint_axis1 (x : Point 2 F) (a : F) :
    update x 1 a = gridTwoPoint (x 0, a) := by
  funext j
  fin_cases j
  · rw [update_of_ne (by decide)]
    rfl
  · change update x 1 a 1 = a
    exact update_self 1 a x

theorem grid_axisCodeDistance_two (C : Finset (F → S)) (hC : C.Nonempty)
    (f : Point 2 F → S) :
    axisCodeDistance C hC f =
      ((𝔼 y : F, localCodeDistance C hC (fun x => f (gridTwoPoint (x,y)))) +
        (𝔼 x : F, localCodeDistance C hC (fun y => f (gridTwoPoint (x,y))))) / 2 := by
  have h0 : (𝔼 x, localCodeDistance C hC (axisWord f 0 x)) =
      𝔼 y : F, localCodeDistance C hC (fun x => f (gridTwoPoint (x,y))) := by
    calc
      _ = 𝔼 p : F × F, localCodeDistance C hC (fun x => f (gridTwoPoint (x,p.2))) :=
        Fintype.expect_equiv gridTwoEquiv _ _ (fun q => by
          change localCodeDistance C hC (fun a => f (update q 0 a)) =
            localCodeDistance C hC (fun a => f (gridTwoPoint (a, q 1)))
          simp only [gridTwoPoint_axis0])
      _ = _ := by
        rw [Fintype.expect_prod_type]
        change (𝔼 _a : F, 𝔼 y : F, localCodeDistance C hC (fun x => f (gridTwoPoint (x,y)))) = _
        rw [Fintype.expect_const]
  have h1 : (𝔼 x, localCodeDistance C hC (axisWord f 1 x)) =
      𝔼 x : F, localCodeDistance C hC (fun y => f (gridTwoPoint (x,y))) := by
    calc
      _ = 𝔼 p : F × F, localCodeDistance C hC (fun y => f (gridTwoPoint (p.1,y))) :=
        Fintype.expect_equiv gridTwoEquiv _ _ (fun q => by
          change localCodeDistance C hC (fun a => f (update q 1 a)) =
            localCodeDistance C hC (fun a => f (gridTwoPoint (q 0, a)))
          simp only [gridTwoPoint_axis1])
      _ = _ := by
        rw [Fintype.expect_prod_type]
        simp only [Fintype.expect_const]
  unfold axisCodeDistance
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin, h0, h1]
  norm_num

variable {K : Type} [Field K]

omit [Fintype F] [Nonempty F] in
/-- The manuscript's exact Reed–Solomon base bound R₂=32. -/
theorem grid_rs_robust_two (J : Finset K) (hJ : J.Nonempty) (r : ℕ)
    (hr : 128 * r ≤ J.card)
    (C : Finset (J → K)) (hC : C.Nonempty)
    (hCeq : ∀ g, g ∈ C ↔ g ∈ Cslib.Code.reedSolomon Subtype.val (r + 1))
    (f : Point 2 J → K) :
    ∃ h : Point 2 J → K, IsTensorWord (↑C : Set (J → K)) h ∧
      distance h f ≤ 32 * @axisCodeDistance J K _ 2 C hC f := by
  let : Nonempty J := hJ.to_subtype
  let fp (p : J × J) := f (gridTwoPoint p)
  obtain ⟨h, hrow, hcol, hdist⟩ := grid_rs_robust_product J hJ r hr C hC hCeq fp
  let H (x : Point 2 J) := h (gridTwoEquiv x)
  refine ⟨H, ?_, ?_⟩
  · intro i x
    fin_cases i
    · change (fun a => H (update x 0 a)) ∈ C
      simp only [H, gridTwoPoint_axis0]
      exact hrow (x 1)
    · change (fun a => H (update x 1 a)) ∈ C
      simp only [H, gridTwoPoint_axis1]
      exact hcol (x 0)
  · have hh : distance H f = distance h fp :=
      Fintype.expect_equiv gridTwoEquiv _ _ fun q => by
        have hq : gridTwoPoint (gridTwoEquiv q) = q := gridTwoEquiv.symm_apply_apply q
        simp only [H, fp, hq]
    rw [hh, grid_axisCodeDistance_two]
    exact hdist

end Papers.LowTotalDegree.Grid
