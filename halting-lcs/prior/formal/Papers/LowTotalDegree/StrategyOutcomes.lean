module

public import Papers.LowTotalDegree.StrategyDistance
import Mathlib.Tactic

/-! Classical relabeling of outcomes, including subtype extension by zero. -/

@[expose] public section

namespace Papers.LowTotalDegree.StrategyMatrix

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

variable {ι κ A B L R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype A] [Fintype B] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- Group outcomes of a POVM by a deterministic outcome map. -/
def mapOutcome (f : A → L) (M : POVM A ι) : POVM L ι where
  effect l := ∑ a ∈ univ.filter (fun a => f a = l), M.effect a
  posSemidef l := posSemidef_sum _ (fun a _ => M.posSemidef a)
  sum_effect := by rw [Finset.sum_fiberwise]; exact M.sum_effect

@[simp] theorem mapOutcome_effect (f : A → L) (M : POVM A ι) (l : L) :
    (mapOutcome f M).effect l = ∑ a ∈ univ.filter (fun a => f a = l), M.effect a := rfl

theorem mapOutcome_effect_eq (f : A → L) (hf : Function.Injective f) (M : POVM A ι) (a : A) :
    (mapOutcome f M).effect (f a) = M.effect a := by
  rw [mapOutcome_effect, Finset.sum_eq_single a]
  · intro b hb h
    exact (h (hf (mem_filter.mp hb).2)).elim
  · simp

theorem mapOutcome_effect_zero (f : A → L) (M : POVM A ι) (l : L)
    (hl : ∀ a, f a ≠ l) : (mapOutcome f M).effect l = 0 := by simp [hl]

theorem mapOutcome_isProj (f : A → L) (M : POVM A ι) (hM : EndToEnd.IsProjPOVM M) :
    EndToEnd.IsProjPOVM (mapOutcome f M) := by
  intro l
  let s := univ.filter (fun a => f a = l)
  have horth := Round.orth_of_sum_one (fun a => ⟨(M.posSemidef a).isHermitian.eq, hM a⟩)
    M.sum_effect
  change (∑ a ∈ s, M.effect a) * (∑ a ∈ s, M.effect a) = _
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single a]
  · exact hM a
  · intro b _ h
    exact horth a b h.symm
  · exact fun h => (h ha).elim

/-- A measurement on codeword labels becomes an all-words measurement with zero effects
off the code. -/
def extendOutcomes (C : Finset L) (M : POVM {l // l ∈ C} ι) : POVM L ι :=
  mapOutcome Subtype.val M

@[simp] theorem extendOutcomes_zero (C : Finset L) (M : POVM {l // l ∈ C} ι) (l : L)
    (hl : l ∉ C) : (extendOutcomes C M).effect l = 0 :=
  mapOutcome_effect_zero _ M l fun a h => hl (h ▸ a.property)

theorem extendOutcomes_isProj (C : Finset L) (M : POVM {l // l ∈ C} ι)
    (hM : EndToEnd.IsProjPOVM M) : EndToEnd.IsProjPOVM (extendOutcomes C M) :=
  mapOutcome_isProj _ M hM

/-- A joint pair probability for grouped measurements is the total probability over its two
fibers. Either grouping can be the identity. -/
theorem prob_mapOutcome (ψ : EuclideanSpace ℂ (ι × κ)) (f : A → L) (g : B → R)
    (M : POVM A ι) (N : POVM B κ) (l : L) (r : R) :
    ((mapOutcome f M).kronecker (mapOutcome g N)).prob ψ (l,r) =
      ∑ a ∈ univ.filter (fun a => f a = l), ∑ b ∈ univ.filter (fun b => g b = r),
        (M.kronecker N).prob ψ (a,b) := by
  simp only [prob_trace, mapOutcome_effect, Matrix.transpose_sum, Matrix.sum_mul,
    Matrix.mul_sum, trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]

open scoped Classical in
/-- Deterministic relabeling pulls back the event without changing its probability. -/
theorem pr_mapOutcome (ψ : EuclideanSpace ℂ (ι × κ)) (f : A → L) (g : B → R)
    (M : POVM A ι) (N : POVM B κ) (bad : L → R → Prop) :
    EndToEnd.pr ψ (mapOutcome f M) (mapOutcome g N) bad =
      EndToEnd.pr ψ M N (fun a b => bad (f a) (g b)) := by
  unfold EndToEnd.pr
  simp only [prob_mapOutcome]
  calc _ =
      ∑ l, ∑ a ∈ univ.filter (fun a => f a = l), ∑ r,
        ∑ b ∈ univ.filter (fun b => g b = r),
          if bad (f a) (g b) then (M.kronecker N).prob ψ (a,b) else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h
        · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
          rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, ite_eq_left h]
        · symm
          apply Finset.sum_eq_zero
          intro a ha
          apply Finset.sum_eq_zero
          intro b hb
          rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, ite_eq_right h]
    _ = _ := by
      simp only [Finset.sum_fiberwise]

theorem mapOutcome_id [DecidableEq A] (M : POVM A ι) : mapOutcome id M = M :=
  POVM.ext fun a => mapOutcome_effect_eq id Function.injective_id M a

/-- Grouping the left effects and testing an event is the original evaluation event. -/
theorem pr_mapOutcome_left
    (ψ : EuclideanSpace ℂ (ι × κ)) (f : A → L) (M : POVM A ι) (N : POVM B κ)
    (bad : L → B → Prop) :
    EndToEnd.pr ψ (mapOutcome f M) N bad = EndToEnd.pr ψ M N (fun a b => bad (f a) b) := by
  classical
  simpa only [mapOutcome_id, id_eq] using pr_mapOutcome ψ f id M N bad

/-- Grouping the right effects and testing an event is the original evaluation event. -/
theorem pr_mapOutcome_right
    (ψ : EuclideanSpace ℂ (ι × κ)) (g : B → R) (M : POVM A ι) (N : POVM B κ)
    (bad : A → R → Prop) :
    EndToEnd.pr ψ M (mapOutcome g N) bad = EndToEnd.pr ψ M N (fun a b => bad a (g b)) := by
  classical
  simpa only [mapOutcome_id, id_eq] using pr_mapOutcome ψ id g M N bad


/-- Taking the physical transpose commutes with classical grouping. -/
theorem mapOutcome_transpose (f : A → L) (M : POVM A ι) :
    mapOutcome f (transposePOVM M) = transposePOVM (mapOutcome f M) := by
  apply POVM.ext
  intro l
  change (∑ a ∈ univ.filter (fun a => f a = l), (M.effect a)ᵀ) =
    (∑ a ∈ univ.filter (fun a => f a = l), M.effect a)ᵀ
  rw [Matrix.transpose_sum]

/-- The matrix formulation and cslib formulation of POVMs are definitionally compatible. -/
def ofEffects (M : A → Matrix ι ι ℂ) (hM : Comparison.IsPOVM M) : POVM A ι :=
  ⟨M, hM.1, hM.2⟩

end Papers.LowTotalDegree.StrategyMatrix
