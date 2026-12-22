module

public import Papers.LowTotalDegree.ProjectionPCPFieldChecks
import Mathlib.Tactic

/-! Turn the actual coefficient answer of check 1 into a line word
for the pinned mixed total-degree theorem. An over-degree answer
always rejects in the actual check, so mapping it to the zero word
can only increase its probability of succeeding. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldLineWords

open EndToEnd Finset Polynomial
open BCSHalting LocalVerifierSampler
open ProjectionPCPLineLaw ProjectionPCPFieldChecks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {q s : ℕ}

def word (e : F ≃ Fin q) (l : Line F s) (P : F[X]) (x : Fin s → F) : F :=
  if hx : x ∈ l.val then P.eval ((parameterEquiv e l).symm ⟨x, hx⟩) else 0

theorem at_point (e : F ≃ Fin q) (l : Line F s) (P : F[X]) (t : F) :
    word e l P (CanonicalVerifierLines.point e l t) = P.eval t := by
  have h : ((parameterEquiv e l) t).val ∈ l.val := ((parameterEquiv e l) t).property
  change word e l P ((parameterEquiv e l) t).val = _
  rw [word, dite_eq_left h]
  exact congrArg P.eval ((parameterEquiv e l).symm_apply_apply t)

theorem legal_of_degree (e : F ≃ Fin q) (l : Line F s) (P : F[X])
    (hP : P.natDegree ≤ s) : Legal (code F s s) l.val (word e l P) := by
  rw [← CanonicalVerifierLines.line_eq e l]
  apply (legal_iff_univariate (CanonicalVerifierLines.step_ne_zero e l) (word e l P)).2
  exact ⟨P, hP, at_point e l P⟩

def legalAnswer (e : F ≃ Fin q) (l : Line F s) (p : Answer F s) : (Fin s → F) → F :=
  if (decodeAnswer p).natDegree ≤ s then word e l (decodeAnswer p) else word e l 0

theorem legalAnswer_legal (e : F ≃ Fin q) (l : Line F s) (p : Answer F s) :
    Legal (code F s s) l.val (legalAnswer e l p) := by
  unfold legalAnswer
  split_ifs with h
  · exact legal_of_degree e l _ h
  · exact legal_of_degree e l _ (by simp)

theorem accepts_implies_agrees (e : F ≃ Fin q) (l : Line F s) (p : Answer F s) (t b : F)
    (h : lineAccept p t b = true) :
    legalAnswer e l p (CanonicalVerifierLines.point e l t) = b := by
  have hp : (decodeAnswer p).natDegree ≤ s ∧ (decodeAnswer p).eval t = b := of_decide_eq_true h
  rw [legalAnswer, ite_eq_left hp.1, at_point, hp.2]

end Papers.LowTotalDegree.ProjectionPCPFieldLineWords
