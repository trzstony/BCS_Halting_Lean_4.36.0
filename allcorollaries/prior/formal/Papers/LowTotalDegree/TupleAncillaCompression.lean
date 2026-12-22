module

public import Papers.LowTotalDegree.TupleFinalTransfer
import Mathlib.Tactic

/-! A strategy whose measurements have been dilated using fixed local
isometries can implement the final private mixtures on the exact original
state. In particular the original pure state's Schmidt rank is unchanged. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Matrix Cslib.Quantum EndToEnd StrategyMatrix DiagonalSampling
open _root_.Papers.LowTotalDegree.Dilation

variable {A B X Y J ι κ n m : Type}
  [Fintype A] [Fintype B] [Fintype J] [Fintype ι] [Fintype κ] [Fintype n] [Fintype m]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq n] [DecidableEq m]

omit [Fintype J] in
/-- Compress the final question-dependent POVMs on each player's side.
Every answer event has exactly its original probability against the given
original pure vector, including when the event depends on the verifier seed. -/
theorem private_ancilla_compression
    (ψ : EuclideanSpace ℂ (ι × κ)) (U : Matrix n ι ℂ) (V : Matrix m κ ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M : X → POVM A n) (N : Y → POVM B m)
    (ask₁ : J → X) (ask₂ : J → Y) (reject : J → A → B → Prop) :
    ∃ M' : X → POVM A ι, ∃ N' : Y → POVM B κ,
      ∀ j, pr ψ (M' (ask₁ j)) (N' (ask₂ j)) (reject j) =
        pr (hs (U * coeff ψ * Vᴴ)) (M (ask₁ j)) (N (ask₂ j)) (reject j) := by
  refine ⟨fun x => compressPOVM U hU (M x),
    fun y => transposePOVM (compressPOVM V hV (transposePOVM (N y))), ?_⟩
  intro j
  have he : transposePOVM (transposePOVM (N (ask₂ j))) = N (ask₂ j) :=
    POVM.ext fun b => Matrix.transpose_transpose ((N (ask₂ j)).effect b)
  have hp := pr_isometric ψ U V hU hV (M (ask₁ j)) (transposePOVM (N (ask₂ j))) (reject j)
  rw [he] at hp
  exact hp.symm

/-- The averaged rejection of the compressed strategy is unchanged. -/
theorem private_ancilla_compression_average
    (ψ : EuclideanSpace ℂ (ι × κ)) (U : Matrix n ι ℂ) (V : Matrix m κ ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M : X → POVM A n) (N : Y → POVM B m)
    (ask₁ : J → X) (ask₂ : J → Y) (reject : J → A → B → Prop) {δ : ℝ}
    (h : avg Finset.univ (fun j => pr (hs (U * coeff ψ * Vᴴ))
      (M (ask₁ j)) (N (ask₂ j)) (reject j)) ≤ δ) :
    ∃ M' : X → POVM A ι, ∃ N' : Y → POVM B κ,
      avg Finset.univ (fun j => pr ψ (M' (ask₁ j)) (N' (ask₂ j)) (reject j)) ≤ δ := by
  obtain ⟨M', N', hp⟩ := private_ancilla_compression ψ U V hU hV M N ask₁ ask₂ reject
  exact ⟨M', N', by simpa only [hp] using h⟩

end Papers.LowTotalDegree.Tuple
