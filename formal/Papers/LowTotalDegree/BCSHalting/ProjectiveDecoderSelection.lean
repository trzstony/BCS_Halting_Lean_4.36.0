module

public import Papers.LowTotalDegree.BCSHalting.MeasurableThreeBounds
public import Papers.LowTotalDegree.BCSHalting.EnsembleOptimization
public import Papers.LowTotalDegree.Filter
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic

/-! Compact original-space projective actions; one measurable pair of decoders
can be selected for three jointly measurable bounds. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N L : Type*} [Fintype N] [DecidableEq N] [Fintype L]

theorem projective_set_compact :
    IsCompact {P : L → Matrix N N ℂ | Filter.IsProjMeas P} := by
  let C : Set (L → Matrix N N ℂ) := {P | Ensemble (1 : Matrix N N ℂ) P}
  have hC : IsCompact C := ensemble_compact (1 : Matrix N N ℂ)
  refine hC.of_isClosed_subset ?_ ?_
  · have he : {P : L → Matrix N N ℂ | Filter.IsProjMeas P} =
        (⋂ i, {P : L → Matrix N N ℂ | (P i)ᴴ = P i}) ∩
        (⋂ i, {P : L → Matrix N N ℂ | P i * P i = P i}) ∩
        {P : L → Matrix N N ℂ | ∑ i, P i = 1} := by
      ext P
      simp [Filter.IsProjMeas, forall_and, and_assoc]
    rw [he]
    exact ((isClosed_iInter fun i =>
      isClosed_eq ((continuous_apply i).matrix_conjTranspose) (continuous_apply i)).inter
      (isClosed_iInter fun i =>
        isClosed_eq ((continuous_apply i).matrix_mul (continuous_apply i))
          (continuous_apply i))).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · intro P hP
    refine ⟨fun i => ?_, hP.2⟩
    have hi := Matrix.posSemidef_conjTranspose_mul_self (P i)
    rwa [(hP.1 i).1, (hP.1 i).2] at hi

theorem projective_set_nonempty [Nonempty L] :
    {P : L → Matrix N N ℂ | Filter.IsProjMeas P}.Nonempty := by
  classical
  let l₀ : L := Classical.choice inferInstance
  let P (l : L) : Matrix N N ℂ := if l = l₀ then 1 else 0
  refine ⟨P, ?_, by simp [P]⟩
  intro l
  by_cases hl : l = l₀ <;> simp [P, hl]

local instance {D : Type*} [Finite D] : SecondCountableTopology (Matrix D D ℂ) :=
  inferInstanceAs (SecondCountableTopology (D → D → ℂ))

abbrev DecoderPair (N M L : Type*) := (L → Matrix N N ℂ) × (L → Matrix M M ℂ)

variable {M : Type*} [Fintype M] [DecidableEq M]

def projectiveDecoderPairs : Set (DecoderPair N M L) :=
  {P : L → Matrix N N ℂ | Filter.IsProjMeas P} ×ˢ
    {P : L → Matrix M M ℂ | Filter.IsProjMeas P}

theorem measurable_projective_decoders {S : Type*} [MeasurableSpace S] [Nonempty L]
    (b₁ b₂ b₃ : S × DecoderPair N M L → ℝ)
    (hm₁ : Measurable b₁) (hm₂ : Measurable b₂) (hm₃ : Measurable b₃)
    (hc₁ : ∀ s, ContinuousOn (fun a => b₁ (s, a)) projectiveDecoderPairs)
    (hc₂ : ∀ s, ContinuousOn (fun a => b₂ (s, a)) projectiveDecoderPairs)
    (hc₃ : ∀ s, ContinuousOn (fun a => b₃ (s, a)) projectiveDecoderPairs)
    (hpoint : ∀ s, ∃ a ∈ projectiveDecoderPairs,
      b₁ (s, a) ≤ 0 ∧ b₂ (s, a) ≤ 0 ∧ b₃ (s, a) ≤ 0) :
    ∃ π : S → DecoderPair N M L, Measurable π ∧ ∀ s,
      π s ∈ projectiveDecoderPairs ∧
      b₁ (s, π s) ≤ 0 ∧ b₂ (s, π s) ≤ 0 ∧ b₃ (s, π s) ≤ 0 := by
  exact measurable_three_bounds (Y := DecoderPair N M L) projectiveDecoderPairs
    (projective_set_compact.prod projective_set_compact)
    (projective_set_nonempty.prod projective_set_nonempty)
    b₁ b₂ b₃ hm₁ hm₂ hm₃ hc₁ hc₂ hc₃ hpoint

end Papers.LowTotalDegree.BCSHalting
