module

public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionScalars
import Mathlib.Tactic

/-! Transport the held scalar theorem from the convenient zero-padded
coordinates to the actual selected finite sets with positive atom weights. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Finset Filter HeldRestrictedKernel WeightedRestrictedBoundary
open WeightedAlmostErgodic WeightedCutBoundary
open scoped BigOperators Topology

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

abbrev Selected (B : ∀ i, X i → Bool) (i : ℕ) := {x : X i // B i x = true}

omit [(i : ℕ) → DecidableEq (X i)] in
def selectedMass (μ : ∀ i, X i → ℝ) (B : ∀ i, X i → Bool) (i : ℕ)
    (x : Selected B i) : ℝ := conditionalMass μ B i x.val

def selectedWeight (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (B : ∀ i, X i → Bool) (i : ℕ) (x y : Selected B i) : ℝ :=
  conditionalWeight μ w B i x.val y.val

omit [(i : ℕ) → DecidableEq (X i)] in
def extendSelected (B : ∀ i, X i → Bool) (f : BoundedSeq (Selected B)) : BoundedSeq X :=
  ⟨fun i x => if h : B i x = true then f.val i ⟨x, h⟩ else 0, by
    obtain ⟨K, hK⟩ := f.property
    refine ⟨max K 0, fun i x => ?_⟩
    by_cases h : B i x = true
    · simpa only [dite_eq_left h] using (hK i ⟨x, h⟩).trans (le_max_left _ _)
    · simp only [dite_eq_right h, norm_zero, le_max_right]⟩

omit [(i : ℕ) → DecidableEq (X i)] in
theorem extendSelected_apply (B : ∀ i, X i → Bool) (f : BoundedSeq (Selected B)) (i : ℕ)
    (x : Selected B i) : (extendSelected B f).val i x.val = f.val i x := by
  simp only [extendSelected, dite_eq_left x.property]

theorem sum_selected {Y A : Type} [Fintype Y] [AddCommMonoid A]
    (B : Y → Bool) (F : Y → A) (hF : ∀ x, ¬B x = true → F x = 0) :
    (∑ x : {x : Y // B x = true}, F x.val) = ∑ x, F x := by
  rw [← sum_subtype (univ.filter (fun x => B x = true)) (by simp) F, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : B x = true <;> simp [h, hF]

theorem conditionalWeight_zero_left
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (B : ∀ i, X i → Bool) (i : ℕ) (x y : X i) (hx : ¬B i x = true) :
    conditionalWeight μ w B i x y = 0 := by
  simp [conditionalWeight, heldWeight, restricted, hx]

theorem conditionalWeight_zero_right
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (B : ∀ i, X i → Bool) (i : ℕ) (x y : X i) (hy : ¬B i y = true) :
    conditionalWeight μ w B i x y = 0 := by
  by_cases h : x = y
  · subst y; exact conditionalWeight_zero_left μ w B i x x hy
  · simp [conditionalWeight, heldWeight, restricted, hy, h]

theorem selectedReversible
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i)) :
    Reversible (selectedMass μ B) (selectedWeight μ w B) where
  mass_nonneg i x := restrMass_nonneg (μ i) (B i) (hW.mass_nonneg i) (hB i) x.val
  edge_nonneg i x y := heldWeight_nonneg (μ i) (w i) (B i) (hW.edge_nonneg i) (hB i) x.val y.val
  symmetric i x y := heldWeight_symm (μ i) (w i) (B i) (hW.symmetric i) x.val y.val
  row_sum i x := by
    change (∑ y : Selected B i, conditionalWeight μ w B i x.val y.val) = _
    rw [sum_selected (B i) _ (fun y hy => conditionalWeight_zero_right μ w B i x.val y hy)]
    exact heldWeight_rows (μ i) (w i) (B i) (hW.row_sum i) x.val

omit [(i : ℕ) → DecidableEq (X i)] in
theorem selectedMass_pos (μ : ∀ i, X i → ℝ) (B : ∀ i, X i → Bool)
    (hPos : ∀ i x, 0 < μ i x) (hB : ∀ i, 0 < cutMass (μ i) (B i))
    (i : ℕ) (x : Selected B i) : 0 < selectedMass μ B i x := by
  simp only [selectedMass, conditionalMass, restrMass, x.property, ite_true]
  exact div_pos (hPos i x.val) (hB i)

omit [(i : ℕ) → DecidableEq (X i)] in
theorem selectedMass_sum (μ : ∀ i, X i → ℝ) (B : ∀ i, X i → Bool)
    (hB : ∀ i, 0 < cutMass (μ i) (B i)) (i : ℕ) : ∑ x, selectedMass μ B i x = 1 := by
  change (∑ x : Selected B i, conditionalMass μ B i x.val) = 1
  rw [sum_selected (B i) _ (fun x hx => by simp [conditionalMass, restrMass, hx])]
  exact restrMass_sum (μ i) (B i) (hB i)

theorem selected_dirichlet_eq
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (B : ∀ i, X i → Bool) (i : ℕ) (f : BoundedSeq (Selected B)) :
    dirichletSq (selectedWeight μ w B i) (f.val i) =
      dirichletSq (conditionalWeight μ w B i) ((extendSelected B f).val i) := by
  let g := (extendSelected B f).val i
  let W := conditionalWeight μ w B i
  have hsum :
      (∑ x : Selected B i, ∑ y : Selected B i, W x.val y.val * ‖g x.val - g y.val‖ ^ 2) =
      ∑ x, ∑ y, W x y * ‖g x - g y‖ ^ 2 := by
    calc
      _ = ∑ x : Selected B i, ∑ y, W x.val y * ‖g x.val - g y‖ ^ 2 := by
        refine sum_congr rfl fun x _ =>
          sum_selected (B i) (fun y => W x.val y * ‖g x.val - g y‖ ^ 2) (fun y hy => ?_)
        simp only [W, conditionalWeight_zero_right μ w B i x.val y hy, zero_mul]
      _ = _ := by
        refine sum_selected (B i) (fun x => ∑ y, W x y * ‖g x - g y‖ ^ 2) (fun x hx => ?_)
        simp only [W, conditionalWeight_zero_left μ w B i x _ hx, zero_mul, sum_const_zero]
  unfold dirichletSq
  simp only [g, extendSelected_apply, W] at hsum
  exact congrArg (fun t : ℝ => t / 2) hsum

omit [(i : ℕ) → DecidableEq (X i)] in
theorem selected_massSq_eq (μ : ∀ i, X i → ℝ) (B : ∀ i, X i → Bool)
    (i : ℕ) (f : BoundedSeq (Selected B)) (z : ℂ) :
    massSq (selectedMass μ B i) ((f - scalarSeq z).val i) =
      massSq (conditionalMass μ B i) (((extendSelected B f) - scalarSeq z).val i) := by
  let g := (extendSelected B f).val i
  have hsum := sum_selected (B i)
    (fun x => conditionalMass μ B i x * ‖g x - z‖ ^ 2) (fun x hx => by
      simp [conditionalMass, restrMass, hx])
  change (∑ x : Selected B i, conditionalMass μ B i x.val * ‖f.val i x - z‖ ^ 2) =
    ∑ x, conditionalMass μ B i x * ‖g x - z‖ ^ 2
  simpa only [g, extendSelected_apply] using hsum

/-- On the actual restricted positive-probability spaces, every energy-fixed
bounded complex function in the ultraproduct is a scalar. -/
theorem selected_held_scalar
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i))
    (ω : Ultrafilter ℕ) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i (s : X i → Bool), (∀ x, s x = true → B i x = true) →
      0 < cutMass (μ i) s → cutMass (μ i) s ≤ cutMass (μ i) (B i) / 2 →
      c * cutMass (μ i) s ≤ boundary (w i) s)
    (hOut : Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) ω (𝓝 0))
    (f : BoundedSeq (Selected B)) (hE : EnergyNull (selectedWeight μ w B) ω f) :
    ∃ z : ℂ, L2Null (selectedMass μ B) ω (f - scalarSeq z) := by
  have hE' : EnergyNull (conditionalWeight μ w B) ω (extendSelected B f) :=
    hE.congr' (Eventually.of_forall fun i => selected_dirichlet_eq μ w B i f)
  obtain ⟨z, hz⟩ := held_scalar μ w hW B hB ω c hc hExp hOut _ hE'
  exact ⟨z, hz.congr' (Eventually.of_forall fun i => (selected_massSq_eq μ B i f z).symm)⟩

/-- Scalarity stated for the actual normalized row walk on the selected
subspaces, not just for a vanishing Dirichlet form. -/
theorem selected_held_fixed_scalar
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (hPos : ∀ i x, 0 < μ i x) (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i))
    (ω : Ultrafilter ℕ) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i (s : X i → Bool), (∀ x, s x = true → B i x = true) →
      0 < cutMass (μ i) s → cutMass (μ i) s ≤ cutMass (μ i) (B i) / 2 →
      c * cutMass (μ i) s ≤ boundary (w i) s)
    (hOut : Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) ω (𝓝 0)) :
    let ν := selectedMass μ B
    let W := selectedWeight μ w B
    let hV := selectedReversible μ w hW B hB
    let T := quotientWalk ν W hV (selectedMass_pos μ B hPos hB) ω
    ∀ a, T a = a → ∃ z : ℂ, a = mkClass ν hV.mass_nonneg ω (scalarSeq z) := by
  dsimp only
  intro a ha
  induction a using Quotient.inductionOn' with
  | _ f =>
    let ν := selectedMass μ B
    let W := selectedWeight μ w B
    let hV := selectedReversible μ w hW B hB
    have hE := (mem_invariantAlgebra_iff ν W hV ω f).1
      ((mem_invariantAlgebra_iff_fixed ν W hV (selectedMass_pos μ B hPos hB) ω
        (selectedMass_sum μ B hB) _).2 ha)
    obtain ⟨z, hz⟩ := selected_held_scalar μ w hW B hB ω c hc hExp hOut f hE
    exact ⟨z, (mkClass_eq_iff ν hV.mass_nonneg ω _ _).2 hz⟩

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
