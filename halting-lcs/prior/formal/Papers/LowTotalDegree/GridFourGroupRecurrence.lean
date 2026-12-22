module

public import Papers.LowTotalDegree.GridGroupedHyperplaneStep
public import Papers.LowTotalDegree.GridTwoGroupSampling
public import Papers.LowTotalDegree.GridRobustReindex
import Mathlib.Tactic

/-! Two CMS steps on four equal coordinate groups, retaining the mean
loss on the original axes, rather than the mean over whole blocks. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {A K H : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]
  [Fintype H] [Nonempty H] [DecidableEq H]

omit [Nonempty A] [Nonempty H] [Field K] [Fintype K] in
/-- Slicing a block once preserves the mean over its remaining coordinates. -/
theorem mean_group_slice_axes {G : Type} [Fintype G] [DecidableEq G]
    (code : Finset (A → K)) (hc : code.Nonempty) (f : (G → H → A) → K)
    (i : G) (j : FreeDirections i) (k : H) :
    (𝔼 a : H → A, axisLossAt code hc
      ((planeSlice f i a) ∘ gridBlockEquiv) (j,k)) =
      axisLossAt code hc (f ∘ gridBlockEquiv) (j.val,k) := by
  unfold axisLossAt
  rw [← Finset.expect_product', Finset.univ_product_univ]
  let E : ((H → A) × ((FreeDirections i × H) → A)) ≃ ((G × H) → A) :=
    (Equiv.prodCongr (Equiv.refl _) gridBlockEquiv).trans
      ((splitCoordinate i).symm.trans gridBlockEquiv.symm)
  apply Fintype.expect_equiv E
  rintro ⟨a,x⟩
  apply congrArg (localCodeDistance code hc)
  funext b
  change f (insertCoordinate i a (gridBlockEquiv (update x (j,k) b))) =
    f (gridBlockEquiv (update (gridFlatten (insertCoordinate i a (gridBlockEquiv x))) (j.val,k) b))
  apply congrArg f
  rw [← gridFlatten_update_pair]
  change insertCoordinate i a (gridBlockEquiv (update x (j,k) b)) =
    update (insertCoordinate i a (gridBlockEquiv x)) j.val
      (update (insertCoordinate i a (gridBlockEquiv x) j.val) k b)
  have hu : gridBlockEquiv (update x (j,k) b) =
      update (gridBlockEquiv x) j (update (gridBlockEquiv x j) k b) := by
    apply gridBlockEquiv.symm.injective
    exact (gridFlatten_update_pair (gridBlockEquiv x) j k b).symm
  rw [hu, insert_update_free]
  simp only [insertCoordinate, dite_eq_right j.property]

/-- On the free directions of a free direction, project back to the
two surviving labels in the original four-group grid. -/
def nestedFreeGroups (i : Fin 4) (j : FreeDirections i) :
    FreeDirections j ≃ SecondFreeGroup i j.val where
  toFun k := ⟨k.val.val, k.val.property.symm, fun e => k.property (Subtype.ext e.symm)⟩
  invFun k := ⟨⟨k.val, k.property.1.symm⟩, fun e => k.property.2 (congrArg Subtype.val e).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1000000 in
-- Nested product expectations are expanded before the two relabelings.
omit [Nonempty A] [Nonempty H] [Field K] [Fintype K] in
/-- Average the genuine original axis after two independently sampled
group restrictions. Every direction has exactly the original probability. -/
theorem mean_two_group_slice_axes (code : Finset (A → K)) (hc : code.Nonempty)
    (f : (Fin 4 → H → A) → K) :
    (𝔼 h : GridPlane (Fin 4) (H → A),
      𝔼 h' : GridPlane (FreeDirections h.1) (H → A),
      𝔼 j : FreeDirections h'.1 × H, axisLossAt code hc
        ((planeSlice (planeSlice f h.1 h.2) h'.1 h'.2) ∘ gridBlockEquiv) j) =
      𝔼 j : Fin 4 × H, axisLossAt code hc (f ∘ gridBlockEquiv) j := by
  have hInner (i : Fin 4) (a : H → A) (j : FreeDirections i) :
      (𝔼 b : H → A, 𝔼 l : FreeDirections j, 𝔼 k : H, axisLossAt code hc
        ((planeSlice (planeSlice f i a) j b) ∘ gridBlockEquiv) (l,k)) =
        𝔼 l : FreeDirections j, 𝔼 k : H, axisLossAt code hc
          ((planeSlice f i a) ∘ gridBlockEquiv) (l.val,k) := by
    rw [Finset.expect_comm]
    refine expect_congr rfl fun l _ => ?_
    rw [Finset.expect_comm]
    exact expect_congr rfl fun k _ => mean_group_slice_axes code hc (planeSlice f i a) j l k
  have hOuter (i : Fin 4) :
      (𝔼 a : H → A, 𝔼 j : FreeDirections i, 𝔼 l : FreeDirections j,
         𝔼 k : H, axisLossAt code hc ((planeSlice f i a) ∘ gridBlockEquiv) (l.val,k)) =
      𝔼 j : FreeDirections i, 𝔼 l : FreeDirections j,
         𝔼 k : H, axisLossAt code hc (f ∘ gridBlockEquiv) (l.val.val,k) := by
    rw [Finset.expect_comm]
    refine expect_congr rfl fun j _ => ?_
    rw [Finset.expect_comm]
    refine expect_congr rfl fun l _ => ?_
    rw [Finset.expect_comm]
    exact expect_congr rfl fun k _ => mean_group_slice_axes code hc f i l.val k
  have hRelabel (i : Fin 4) (j : FreeDirections i) :
      (𝔼 l : FreeDirections j, 𝔼 k : H,
        axisLossAt code hc (f ∘ gridBlockEquiv) (l.val.val,k)) =
      𝔼 l : SecondFreeGroup i j.val, 𝔼 k : H,
        axisLossAt code hc (f ∘ gridBlockEquiv) (l.val,k) :=
    Fintype.expect_equiv (nestedFreeGroups i j) _ _ fun _ => rfl
  let G (l : Fin 4) := 𝔼 k : H, axisLossAt code hc (f ∘ gridBlockEquiv) (l,k)
  calc
    _ = 𝔼 i : Fin 4, 𝔼 a : H → A, 𝔼 j : FreeDirections i, 𝔼 l : FreeDirections j,
        𝔼 k : H, axisLossAt code hc ((planeSlice f i a) ∘ gridBlockEquiv) (l.val,k) := by
      rw [Fintype.expect_prod_type]
      refine expect_congr rfl fun i _ => expect_congr rfl fun a _ => ?_
      rw [Fintype.expect_prod_type]
      refine expect_congr rfl fun j _ => ?_
      calc
        _ = 𝔼 b : H → A, 𝔼 l : FreeDirections j, 𝔼 k : H, axisLossAt code hc
            ((planeSlice (planeSlice f i a) j b) ∘ gridBlockEquiv) (l,k) := by
          exact expect_congr rfl fun b _ => Fintype.expect_prod_type _
        _ = _ := hInner i a j
    _ = 𝔼 i : Fin 4, 𝔼 j : FreeDirections i, 𝔼 l : FreeDirections j, G l.val.val :=
      expect_congr rfl fun i _ => hOuter i
    _ = 𝔼 i : Fin 4, 𝔼 j : FreeDirections i, 𝔼 l : SecondFreeGroup i j.val, G l.val :=
      expect_congr rfl fun i _ => expect_congr rfl fun j _ => hRelabel i j
    _ = 𝔼 l, G l := sequential_remaining_uniform G
    _ = _ := (Fintype.expect_prod_type _).symm

set_option linter.unusedFintypeInType false in
-- The proof enumerates legal hyperplanes using finiteness of the scalar field.
open scoped Classical in
omit [Nonempty H] in
/-- The two hyperplane steps cost at most 169, with the smaller-grid
constant applied once on the ungrouped half-sized grid. -/
theorem four_group_robustness
    (C : Submodule K (A → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    (code : Finset (A → K)) (hc : code.Nonempty)
    {d : ℕ} (hd₀ : 0 < d) (hd₁ : d ≤ Fintype.card (H → A))
    (hDist : ∀ f g : tensorGridSubmodule C H, f ≠ g →
      (univ.filter (fun x => f.val x = g.val x)).card + d ≤ Fintype.card (H → A))
    (hThree : 12 / ((d : ℝ) / Fintype.card (H → A)) ^ 3 ≤ 13)
    (hFour : 12 / ((d : ℝ) / Fintype.card (H → A)) ^ 4 ≤ 13)
    (R : ℝ)
    (hRob : ∀ (i : Fin 4) (j : FreeDirections i),
      UniformRobustness C code hc (FreeDirections j × H) R) :
    UniformRobustness C code hc (Fin 4 × H) (169 * R) := by
  classical
  intro f
  let B := tensorGridSubmodule C H
  let g := f ∘ gridFlatten
  have hBc : ∀ a, (fun _ => a) ∈ B := tensorGridSubmodule_const C hconst
  have hStep₁ (i : Fin 4) (a : H → A) :
      ∃ v ∈ tensorGridSubmodule B (FreeDirections i),
      distance (planeSlice g i a) v ≤ 13 * R *
        𝔼 h : GridPlane (FreeDirections i) (H → A), 𝔼 j : FreeDirections h.1 × H,
          axisLossAt code hc ((planeSlice (planeSlice g i a) h.1 h.2) ∘ gridBlockEquiv) j := by
    have hcard : 3 ≤ Fintype.card (FreeDirections i) := (first_free_card i).ge
    let : Nonempty (FreeDirections i) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv, hdist⟩ := grid_cms_nearest_hyperplane hcard B hBc hd₀ hd₁ hDist
      (planeSlice g i a)
    rw [first_free_card] at hdist
    refine ⟨v, hv, hdist.trans ?_⟩
    have hx (h : GridPlane (FreeDirections i) (H → A)) :
        planeNearestLoss B (planeSlice g i a) h ≤ R *
          𝔼 j : FreeDirections h.1 × H,
            axisLossAt code hc ((planeSlice (planeSlice g i a) h.1 h.2) ∘ gridBlockEquiv) j := by
      obtain ⟨w, hw, hh⟩ := hRob i h.1 ((planeSlice (planeSlice g i a) h.1 h.2) ∘ gridBlockEquiv)
      let u := w ∘ gridFlatten
      have hu : u ∈ tensorGridSubmodule B (FreeDirections h.1) :=
        (tensorGridSubmodule_group C w).1 hw
      have he : distance (planeSlice (planeSlice g i a) h.1 h.2) u =
          distance ((planeSlice (planeSlice g i a) h.1 h.2) ∘ gridBlockEquiv) w :=
        Fintype.expect_equiv gridBlockEquiv.symm _ _ fun x => by
          simp only [u, Function.comp_apply]
          rfl
      rw [← he] at hh
      exact (plane_nearest_le_slice B (planeSlice g i a) h u hu).trans hh
    have hPos : 0 ≤ (𝔼 h, planeNearestLoss B (planeSlice g i a) h) :=
      expect_nonneg fun h _ => Finset.le_inf' _ _ fun w _ => expect_nonneg fun x _ => by
        unfold mismatch
        split <;> norm_num
    calc
      _ ≤ 13 * 𝔼 h, planeNearestLoss B (planeSlice g i a) h :=
        mul_le_mul_of_nonneg_right hThree hPos
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hAvg := expect_le_expect (s := (univ : Finset (GridPlane (FreeDirections i) (H → A))))
          (fun h _ => hx h)
        have hEq := Finset.mul_expect (univ : Finset (GridPlane (FreeDirections i) (H → A)))
          (fun h => 𝔼 j : FreeDirections h.1 × H, axisLossAt code hc
            ((planeSlice (planeSlice g i a) h.1 h.2) ∘ gridBlockEquiv) j) R
        exact hAvg.trans_eq hEq.symm
  obtain ⟨v, hv, hd⟩ := grid_cms_nearest_hyperplane (by decide : 3 ≤ Fintype.card (Fin 4))
    B hBc hd₀ hd₁ hDist g
  rw [Fintype.card_fin] at hd
  let w := v ∘ gridBlockEquiv
  have hw : w ∈ tensorGridSubmodule C (Fin 4 × H) := by
    apply (tensorGridSubmodule_group C w).mpr
    have hComp : (fun x => w (gridFlatten x)) = v := by
      funext x
      exact congrArg v (gridBlockEquiv.apply_symm_apply x)
    rw [hComp]
    exact hv
  refine ⟨w, hw, ?_⟩
  have he : distance f w = distance g v :=
    Fintype.expect_equiv gridBlockEquiv _ _ fun _ => rfl
  have hPos : 0 ≤ (𝔼 h, planeNearestLoss B g h) :=
    expect_nonneg fun h _ => Finset.le_inf' _ _ fun w _ => expect_nonneg fun x _ => by
      unfold mismatch
      split <;> norm_num
  rw [he]
  refine hd.trans ((mul_le_mul_of_nonneg_right hFour hPos).trans ?_)
  have hLocal (h : GridPlane (Fin 4) (H → A)) :
      planeNearestLoss B g h ≤ 13 * R *
        𝔼 h' : GridPlane (FreeDirections h.1) (H → A), 𝔼 j : FreeDirections h'.1 × H,
          axisLossAt code hc ((planeSlice (planeSlice g h.1 h.2) h'.1 h'.2) ∘ gridBlockEquiv) j :=
    by
      obtain ⟨u, hu, hh⟩ := hStep₁ h.1 h.2
      exact (plane_nearest_le_slice B g h u hu).trans hh
  let F (h : GridPlane (Fin 4) (H → A)) :=
    𝔼 h' : GridPlane (FreeDirections h.1) (H → A), 𝔼 j : FreeDirections h'.1 × H,
      axisLossAt code hc ((planeSlice (planeSlice g h.1 h.2) h'.1 h'.2) ∘ gridBlockEquiv) j
  have hMean : (𝔼 h, planeNearestLoss B g h) ≤ (13 * R) * 𝔼 h, F h :=
    (expect_le_expect (fun h _ => hLocal h)).trans_eq (Finset.mul_expect univ F _).symm
  have hFunc : g ∘ gridBlockEquiv = f := by
    funext x
    exact congrArg f (gridBlockEquiv.symm_apply_apply x)
  have hEq : (𝔼 h, F h) = 𝔼 i, axisLossAt code hc f i :=
    (mean_two_group_slice_axes code hc g).trans (by rw [hFunc])
  rw [hEq] at hMean
  have hout := mul_le_mul_of_nonneg_left hMean (show (0 : ℝ) ≤ 13 by norm_num)
  simpa only [← mul_assoc, show (13 * 13 : ℝ) = 169 by norm_num] using hout

end Papers.LowTotalDegree.Grid
