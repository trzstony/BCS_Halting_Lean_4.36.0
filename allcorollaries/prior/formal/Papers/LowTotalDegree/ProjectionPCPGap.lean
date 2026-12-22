module

public import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT
public import Papers.LowTotalDegree.ProjectionPCPNonempty
import Mathlib.Tactic

/-! The pinned PCP theorem retains clause multiplicities and already
handles width-one, width-two, and empty clauses. Add the nonempty
formula condition required by the uniform clause sampler. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPGap

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ProjectionPCPNonempty

def gamma₀ : ℝ := 1 / (3 * 2 ^ (77 : ℕ))

theorem gamma₀_pos : 0 < gamma₀ := by
  unfold gamma₀
  positivity

@[fun_prop] theorem ensure_polytime :
    ComputableInPolyTime ensure encCNF encCNF := by
  fun_prop [ensure]

def NonemptyGap (s : ℝ) : PromiseProblem (CNF ℕ) :=
  (GapExactThreeSAT s).restrict {φ | φ ≠ []}

theorem exactThreeSAT_to_nonempty {s : ℝ} (hs : s < 1) :
    PromiseProblem.PolyTimeReducible encCNF encCNF (GapExactThreeSAT s) (NonemptyGap s) := by
  refine ⟨ensure, ensure_polytime, ?_, ?_⟩
  · intro φ hφ
    refine ⟨?_, ensure_ne_nil φ⟩
    rw [yes_GapExactThreeSAT] at hφ ⊢
    exact ⟨ensure_exact_width hφ.1, (ensure_satisfiable_iff φ).2 hφ.2⟩
  · intro φ hφ
    have hPos : 0 < φ.unsatVal :=
      (sub_pos.mpr hs).trans_le ((mem_no_GapExactThreeSAT hs).1 hφ).2
    have h : φ ≠ [] := List.ne_nil_of_length_pos (CNF.length_pos_of_unsatVal_pos hPos)
    exact ⟨by simpa only [ensure_of_ne_nil h] using hφ, ensure_ne_nil φ⟩

theorem nonempty_gap_npHard : PromiseProblem.NPHard encCNF (NonemptyGap (1 - gamma₀)) :=
  GapExactThreeSAT_npHard.trans (exactThreeSAT_to_nonempty (by linarith [gamma₀_pos]))

/-- Soundness is a lower bound for each assignment on the original
list of indexed clauses. -/
theorem finite_gap_inputs {φ : CNF ℕ} (h : φ ∈ (NonemptyGap (1 - gamma₀)).no) :
    0 < φ.length ∧ (∀ c ∈ φ, c.length = 3) ∧
      ∀ σ : ℕ → Bool, gamma₀ ≤ φ.countUnsat σ / φ.length := by
  have hs : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
  have h' := (mem_no_GapExactThreeSAT hs).1 h.1
  have hg : gamma₀ ≤ φ.unsatVal := by linarith only [h'.2]
  exact ⟨CNF.length_pos_of_unsatVal_pos (gamma₀_pos.trans_le hg), h'.1,
    fun σ => hg.trans (φ.unsatVal_le σ)⟩

end Papers.LowTotalDegree.ProjectionPCPGap
