module

public import Papers.LowTotalDegree.ProjectionPCPFieldChecks
import Mathlib.Tactic

/-! One deterministic field strategy wins all three private-coin
branches when its single grid polynomial satisfies the original
clauses. Its answers depend only on the actual sent questions. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldPerfect

open Polynomial
open BCSHalting LocalVerifierSampler CVY
open ProjectionPCPCurves ProjectionPCPCurveRestriction ProjectionPCPFieldCurves
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s d : ℕ}
variable (C : Config F m ℓ q)

def honestInner (P : MvPolynomial (Fin m) F) (j : Job F m ℓ) : MvPolynomial (Fin s) F :=
  binaryLift s (restrict (outerCurve C j) P)

theorem honestInner_degree (P : MvPolynomial (Fin m) F) (j : Job F m ℓ) :
    (honestInner (s := s) C P j).totalDegree ≤ s :=
  binaryLift_totalDegree_le _ _

theorem outerDegree (j : Job F m ℓ) (i : Fin m) : (outerCurve C j i).natDegree ≤ 3 := by
  cases j with
  | inl l =>
    exact (natDegree_le_of_degree_le (ProjectionPCPLineLaw.degree_polynomial C.labels l i)).trans
      (by decide)
  | inr jw =>
    exact natDegree_le_of_degree_le
      (degree_curve_le C.outerNodes C.outerInjective (C.clausePoints jw.1) jw.2 i)

theorem honestInner_moment (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d)
    (hSize : 3 * d < 2 ^ s) (j : Job F m ℓ) (t : F) :
    MvPolynomial.eval (moment s t) (honestInner C P j) =
      MvPolynomial.eval (outerPoint C j t) P := by
  let r := restrict (outerCurve C j) P
  have hr : r.natDegree < 2 ^ s :=
    (natDegree_restrict_le _ 3 (outerDegree C j) P d hP).trans_lt (by
      rwa [Nat.mul_comm])
  change MvPolynomial.eval (fun i : Fin s => t ^ (2 ^ i.val)) (binaryLift s r) = _
  rw [← eval_momentRestrict, momentRestrict_binaryLift s r hr]
  exact eval_restrict _ _ _

def encode (P : F[X]) : Answer F s := fun k => P.coeff k.val

omit [Fintype F] [DecidableEq F] in
theorem decode_encode (P : F[X]) (hP : P.natDegree ≤ 4 * s) :
    decodeAnswer (encode (s := s) P) = P := by
  have h : P.natDegree < 4 * s + 1 := by omega
  change (∑ k : Fin (4 * s + 1), monomial k.val (P.coeff k.val)) = P
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  exact (P.as_sum_range' _ h).symm

/-- Alice's answer depends on the received job, line, or curve, not on
the hidden parameter or on which curve test the verifier runs. -/
def honestAlice (P : MvPolynomial (Fin m) F) : AliceQuestion F m ℓ s → Answer F s
  | .inl (j, l) =>
      encode (restrict (ProjectionPCPLineLaw.polynomial C.labels l) (honestInner C P j))
  | .inr (j, _, r) => encode (restrict r (honestInner C P j))

def honestBob (P : MvPolynomial (Fin m) F) : BobQuestion F m ℓ s → F
  | .inl (j, z) => MvPolynomial.eval z (honestInner C P j)
  | .inr x => MvPolynomial.eval x P

theorem raw_curve_degree (P : MvPolynomial (Fin m) F) (j : Job F m ℓ)
    (t : F) (w : Fin s → F) :
    (restrict (innerCurve C j t w) (honestInner C P j)).natDegree ≤ innerCount j * s := by
  rw [Nat.mul_comm]
  exact natDegree_curve_restrict_le _ (innerParameters_injective C j) _ _ _
    (honestInner_degree C P j)

theorem raw_curve_allowed (P : MvPolynomial (Fin m) F) (j : Job F m ℓ)
    (t : F) (w : Fin s → F) :
    (restrict (innerCurve C j t w) (honestInner C P j)).natDegree ≤ 4 * s := by
  have h : innerCount j ≤ 4 := by cases j <;> simp [innerCount]
  exact (raw_curve_degree C P j t w).trans (Nat.mul_le_mul_right _ h)

theorem raw_curve_clause_ok (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d)
    (hSize : 3 * d < 2 ^ s) (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (sat : ∀ j, ∃ i, read (MvPolynomial.eval (C.clausePoints j i) P) = signs j i)
    (j : Job F m ℓ) (t : F) (w : Fin s → F) :
    clauseOK C read signs j (restrict (innerCurve C j t w) (honestInner C P j)) = true := by
  cases j with
  | inl l => rfl
  | inr jw =>
    obtain ⟨i, hi⟩ := sat jw.1
    change decide (∃ k : Fin 3, read ((restrict (innerCurve C (.inr jw) t w)
      (honestInner C P (.inr jw))).eval (C.innerNodes k.succ)) = signs jw.1 k) = true
    apply decide_eq_true
    refine ⟨i, ?_⟩
    change read ((restrict (curve C.innerNodes (innerClausePoints C.outerNodes t) w)
      (honestInner C P (.inr jw))).eval (C.innerNodes i.succ)) = _
    rw [eval_curve_restrict, point_at_node C.innerNodes C.innerInjective]
    change read (MvPolynomial.eval (moment s (C.outerNodes i))
      (honestInner C P (.inr jw))) = _
    rw [honestInner_moment C P hP hSize]
    rw [show jw = (jw.1, jw.2) from rfl, outer_clause_node]
    exact hi

theorem honest_inner_wins (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d)
    (hSize : 3 * d < 2 ^ s) (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (sat : ∀ j, ∃ i, read (MvPolynomial.eval (C.clausePoints j i) P) = signs j i)
    (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F) :
    innerAccept C read signs j (honestAlice C P (innerQuestions C j t w u).1) u
      (honestBob C P (innerQuestions C j t w u).2) = true := by
  change curveAccept C read signs j (encode (restrict (innerCurve C j t w)
    (honestInner C P j))) u (MvPolynomial.eval (innerPoint C j t w u) (honestInner C P j)) = true
  rw [curveAccept_iff, decode_encode _ (raw_curve_allowed C P j t w)]
  exact ⟨raw_curve_degree C P j t w, eval_curve_restrict _ _ _ _ _,
    raw_curve_clause_ok C P hP hSize read signs sat j t w⟩

theorem honest_outer_wins (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d)
    (hSize : 3 * d < 2 ^ s) (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (sat : ∀ j, ∃ i, read (MvPolynomial.eval (C.clausePoints j i) P) = signs j i)
    (j : Job F m ℓ) (t : F) (w : Fin s → F) :
    outerAccept C read signs j (honestAlice C P (outerQuestions C j t w).1)
      (honestBob C P (outerQuestions C j t w).2) = true := by
  change curveAccept C read signs j (encode (restrict (innerCurve C j t w)
    (honestInner C P j))) (C.innerNodes 0) (MvPolynomial.eval (outerPoint C j t) P) = true
  rw [curveAccept_iff, decode_encode _ (raw_curve_allowed C P j t w)]
  refine ⟨raw_curve_degree C P j t w, ?_,
    raw_curve_clause_ok C P hP hSize read signs sat j t w⟩
  rw [← innerParameters_first C j]
  change (restrict (curve (innerParameters C j) (innerTargets C j t) w)
    (honestInner C P j)).eval (innerParameters C j (firstInnerIndex j)) = _
  rw [eval_curve_restrict, point_at_node _ (innerParameters_injective C j), innerTargets_first]
  exact honestInner_moment C P hP hSize j t

theorem honest_line_wins (P : MvPolynomial (Fin m) F)
    (j : Job F m ℓ) (l : Line F s) (t : F) :
    let qs := lineQuestions j l (CanonicalVerifierLines.point C.labels l t)
    lineAccept (honestAlice C P qs.1) t (honestBob C P qs.2) = true := by
  let U := honestInner (s := s) C P j
  let c := ProjectionPCPLineLaw.polynomial C.labels l
  have hd : (restrict c U).natDegree ≤ s := by
    simpa only [Nat.mul_one] using natDegree_restrict_le c 1
      (fun k => natDegree_le_of_degree_le (ProjectionPCPLineLaw.degree_polynomial C.labels l k))
      U s (honestInner_degree C P j)
  change lineAccept (encode (restrict c U)) t
    (MvPolynomial.eval (CanonicalVerifierLines.point C.labels l t) U) = true
  rw [lineAccept, decode_encode _ (hd.trans (by omega))]
  apply decide_eq_true
  refine ⟨hd, ?_⟩
  rw [eval_restrict, show (fun i => (c i).eval t) = CanonicalVerifierLines.point C.labels l t from
    ProjectionPCPLineLaw.eval_polynomial C.labels l t]

end Papers.LowTotalDegree.ProjectionPCPFieldPerfect
