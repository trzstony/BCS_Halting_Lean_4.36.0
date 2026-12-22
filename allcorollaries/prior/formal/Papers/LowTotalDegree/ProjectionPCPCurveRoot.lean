module

public import Papers.LowTotalDegree.ProjectionPCPCurves
public import Papers.LowTotalDegree.FSBackportRootCount
import Mathlib.Tactic

/-! Polynomial separation on the actual finite parameter sets after
removing the prescribed nodes. The same half-distance estimate applies
to both comparisons in the projection-game reduction. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCurveRoot

open Finset Polynomial ProjectionPCPCurves

variable {F : Type} [Field F] [DecidableEq F]

theorem card_eval_agreements_le (s : Finset F) (P Q : F[X]) (d : ℕ)
    (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (s.filter fun t => P.eval t = Q.eval t).card ≤ d := by
  have h := card_filter_eval_eq_zero_le (sub_ne_zero.mpr hne) s
  simp only [eval_sub, sub_eq_zero] at h
  exact h.trans ((natDegree_sub_le _ _).trans (max_le hP hQ))

theorem card_twice_eval_disagreements_ge (s : Finset F) (P Q : F[X]) (d : ℕ)
    (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hs : 2 * d ≤ s.card) :
    s.card ≤ 2 * (s.filter fun t => P.eval t ≠ Q.eval t).card := by
  have hCount : (s.filter fun t => P.eval t = Q.eval t).card +
      (s.filter fun t => P.eval t ≠ Q.eval t).card = s.card := by
    simpa only [ne_eq] using
      card_filter_add_card_filter_not (s := s) (fun t => P.eval t = Q.eval t)
  have hAgree := card_eval_agreements_le s P Q d hne hP hQ
  omega

theorem outside_eval_detects [Fintype F] {p d : ℕ} (nodes : Fin p → F)
    (hNodes : Function.Injective nodes) (hRoom : 2 * d ≤ Fintype.card F - p)
    (P Q : F[X]) (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (outside nodes).card ≤ 2 * ((outside nodes).filter fun t => P.eval t ≠ Q.eval t).card :=
  card_twice_eval_disagreements_ge _ P Q d hne hP hQ (by rwa [card_outside nodes hNodes])

end Papers.LowTotalDegree.ProjectionPCPCurveRoot
