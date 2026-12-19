module

public import Papers.LowTotalDegree.BCSHalting.FixedSpanPermutationOrbit
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic

/-! The residual orthogonality for disjoint tuples is an exact
consequence of commuting, symmetric, idempotent column projections.
A mark outside the current tuple is fixed by its column projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CommutingColumnProjections

open Finset FixedSpanAngleAveraging
open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Family (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  proj : X → Module.End ℝ H
  commute : ∀ i j, Commute (proj i) (proj j)
  idempotent : ∀ i, proj i * proj i = proj i
  symmetric : ∀ i x y, ⟪proj i x, y⟫_ℝ = ⟪x, proj i y⟫_ℝ

variable (P : Family X H)

def project (s : Finset X) : Module.End ℝ H :=
  s.noncommProd P.proj (fun i _ j _ _ => P.commute i j)

theorem project_empty : project P ∅ = 1 := by
  unfold project
  exact Finset.noncommProd_empty ..

theorem project_insert [DecidableEq X] (s : Finset X) (i : X) (hi : i ∉ s) :
    project P (insert i s) = P.proj i * project P s := by
  unfold project
  exact Finset.noncommProd_insert_of_notMem s i P.proj _ hi

theorem project_union [DecidableEq X] {s t : Finset X} (h : Disjoint s t) :
    project P (s ∪ t) = project P s * project P t :=
  Finset.noncommProd_union_of_disjoint h _ _

theorem commute_project (i : X) (s : Finset X) : Commute (P.proj i) (project P s) :=
  Finset.noncommProd_commute s _ _ _ (fun j _ => P.commute i j)

theorem project_fixed (s : Finset X) (x : H)
    (h : ∀ i ∈ s, P.proj i x = x) : project P s x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [project_empty]; rfl
  | @insert i s hi ih =>
    rw [project_insert P s i hi]
    change P.proj i (project P s x) = x
    rw [ih (fun j hj => h j (mem_insert_of_mem hj)), h i (mem_insert_self i s)]

theorem project_symmetric (s : Finset X) (x y : H) :
    ⟪project P s x, y⟫_ℝ = ⟪x, project P s y⟫_ℝ := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => rw [project_empty]; rfl
  | @insert i s hi ih =>
    rw [project_insert P s i hi]
    change ⟪P.proj i (project P s x), y⟫_ℝ = ⟪x, P.proj i (project P s y)⟫_ℝ
    rw [P.symmetric, ih]
    have he := congrArg (fun f : Module.End ℝ H => f y) (commute_project P i s).eq.symm
    change project P s (P.proj i y) = P.proj i (project P s y) at he
    rw [he]

theorem proj_absorbs_project (s : Finset X) (i : X) (hi : i ∈ s) :
    P.proj i * project P s = project P s := by
  classical
  have he : project P s = P.proj i * project P (s.erase i) := by
    simpa only [Finset.insert_erase hi] using project_insert P (s.erase i) i (notMem_erase _ _)
  rw [he, ← mul_assoc, P.idempotent]

variable [Fintype X]

theorem project_univ_of_fixed_complement (s : Finset X) (x : H)
    (h : ∀ i ∉ s, P.proj i x = x) : project P univ x = project P s x := by
  classical
  have hu : project P univ = project P s * project P sᶜ := by
    simpa only [Finset.union_compl] using project_union P (s := s) (t := sᶜ) disjoint_compl_right
  rw [hu]
  change project P s (project P sᶜ x) = project P s x
  rw [project_fixed P sᶜ x (fun i hi => h i (mem_compl.mp hi))]

theorem project_univ_fixed (s : Finset X) (x : H) :
    project P s (project P univ x) = project P univ x := by
  apply project_fixed
  intro i _
  exact congrArg (fun f : Module.End ℝ H => f x) (proj_absorbs_project P univ i (mem_univ i))

/-- The product is the actual orthogonal projection onto the common
fixed subspace, characterized by projection membership and residual
orthogonality. -/
theorem project_univ_eq_starProjection (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (hW : ∀ x, x ∈ W ↔ ∀ i, P.proj i x = x) (x : H) :
    project P univ x = W.starProjection x := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (hW _).mpr fun i =>
      congrArg (fun f : Module.End ℝ H => f x) (proj_absorbs_project P univ i (mem_univ i))
  · intro y hy
    rw [inner_sub_left, project_symmetric, project_fixed P univ y (fun i _ => (hW y).mp hy i),
      sub_self]

/-- If two vectors are fixed outside their disjoint exceptional sets,
their residuals from the joint invariant projection are orthogonal. -/
theorem disjoint_residual (s t : Finset X) (hDisjoint : Disjoint s t) (x y : H)
    (hx : ∀ i ∉ s, P.proj i x = x) (hy : ∀ i ∉ t, P.proj i y = y) :
    ⟪x - project P univ x, y - project P univ y⟫_ℝ = 0 := by
  have hProjX : project P s (x - project P univ x) = 0 := by
    rw [map_sub, ← project_univ_of_fixed_complement P s x hx, project_univ_fixed, sub_self]
  have hProjY : project P s (y - project P univ y) = y - project P univ y := by
    have hy' (i : X) (hi : i ∈ s) : P.proj i y = y :=
      hy i (fun hj => disjoint_left.mp hDisjoint hi hj)
    rw [map_sub, project_fixed P s y hy', project_univ_fixed]
  rw [← hProjY, ← project_symmetric P, hProjX, inner_zero_left]

/-- The actual tuple-indexed specialization used by the angle proof. -/
theorem tuple_residual {K L : Type*} [Finite K] [Finite L]
    (f : K ↪ X) (g : L ↪ X) (h : ¬ overlap f g) (x y : H)
    (hx : ∀ i, (∀ a, f a ≠ i) → P.proj i x = x)
    (hy : ∀ i, (∀ b, g b ≠ i) → P.proj i y = y) :
    ⟪x - project P univ x, y - project P univ y⟫_ℝ = 0 := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  refine disjoint_residual P (univ.map f) (univ.map g) ?_ x y ?_ ?_
  · refine disjoint_left.mpr fun i hfi hgi => h ?_
    obtain ⟨a, _, ha⟩ := mem_map.mp hfi
    obtain ⟨b, _, hb⟩ := mem_map.mp hgi
    exact ⟨a, b, ha.trans hb.symm⟩
  · exact fun i hi => hx i (fun a ha => hi (mem_map.mpr ⟨a, mem_univ a, ha⟩))
  · exact fun i hi => hy i (fun b hb => hi (mem_map.mpr ⟨b, mem_univ b, hb⟩))

end Papers.LowTotalDegree.BCSHalting.CommutingColumnProjections
