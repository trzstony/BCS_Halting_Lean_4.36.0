module

public import Papers.LowTotalDegree.OracleCorollaryEffects
import Mathlib.Tactic

/-! Honest perfect completeness is preserved by the equal-probability
choice of the line test and the original oracle verification. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J C X A T : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype X] [Fintype A] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq A] [DecidableEq T]

local notation "D" => Matrix (I × J) (I × J) ℂ

/-- Always return the specified classical answer. -/
def deterministic {D' L : Type} [Fintype D'] [DecidableEq D'] [Fintype L] [DecidableEq L]
    (l : L) : POVM L D' where
  effect l' := if l' = l then 1 else 0
  posSemidef l' := by split <;> first | exact Matrix.PosSemidef.one | exact Matrix.PosSemidef.zero
  sum_effect := by simp

open Classical in
theorem deterministic_prob {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (ρ : D) (l : L) (r : R) (bad : L → R → Prop) :
    MixedBlock.prob ρ (deterministic l) (deterministic r) bad =
      if bad l r then ρ.trace.re else 0 := by
  unfold MixedBlock.prob
  rw [sum_eq_single l]
  · rw [sum_eq_single r]
    · by_cases h : bad l r <;> simp [deterministic, h]
    · intro r' _ hne
      simp [deterministic, hne]
    · simp
  · intro l' _ hne
    simp [deterministic, hne]
  · simp

/-- In an honest play the common polynomial table gives Bob's answer in
both branches. If the original verification rejects no honest transcript,
the mixed verifier's rejection probability is exactly zero. -/
theorem one_query_perfect (ρ : D) (μ : Finset X → ℝ)
    (q : X → A) (w : C → ℝ) (x : C → X) (honest : C → T) (reject : C → T → A → Bool)
    (h : ∀ c, reject c (honest c) (q (x c)) = false) :
    (MixedBlock.loss ρ μ (fun _ => deterministic q) (fun z => deterministic (q z)) +
      ∑ c, w c * MixedBlock.prob ρ (deterministic (honest c))
        (deterministic (q (x c))) (fun t a => reject c t a = true)) / 2 = 0 := by
  simp [MixedBlock.loss, deterministic_prob, h]

/-- The prescribed honest answer is legal on every block whenever it comes
from the polynomial code. -/
theorem honest_line_legal (code : Finset (X → A)) {q : X → A} (hq : q ∈ code)
    (b : Finset X) (g : X → A) (hg : ¬ EndToEnd.Legal code b g) :
    (deterministic (D' := I) q).effect g = 0 := by
  classical
  have hne : g ≠ q := fun he => hg ⟨q, hq, fun z _ => congrFun he z⟩
  simp [deterministic, hne]

end Papers.LowTotalDegree.OracleCorollary
