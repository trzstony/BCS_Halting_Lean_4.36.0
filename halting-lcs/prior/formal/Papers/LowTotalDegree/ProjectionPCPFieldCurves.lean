module

public import Papers.LowTotalDegree.ProjectionPCPCurveRestriction
public import Papers.LowTotalDegree.BCSHalting.CVYBitLifting
import Mathlib.Tactic

/-! The actual dimension switch of the field verifier: a degree-three
outer clause curve can be represented by a degree-s polynomial on the
Frobenius moment coordinates, while the p-node inner sample has a
degree-ps restriction. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldCurves

open Polynomial ProjectionPCPCurves ProjectionPCPCurveRestriction
open BCSHalting.CVY

variable {F : Type} [Field F] {m s d : ℕ}

def moment (s : ℕ) (t : F) : Fin s → F :=
  fun i => t ^ (2 ^ i.val)

/-- Produce the honest degree-s answer from an outer polynomial on
any fixed curve of degree at most p. -/
theorem exists_moment_lift (c : Fin m → F[X]) (p : ℕ)
    (hc : ∀ i, (c i).natDegree ≤ p) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hSize : d * p < 2 ^ s) :
    ∃ U : MvPolynomial (Fin s) F, U.totalDegree ≤ s ∧
      ∀ t, MvPolynomial.eval (moment s t) U =
        MvPolynomial.eval (fun i => (c i).eval t) P := by
  let r := restrict c P
  have hr : r.natDegree < 2 ^ s := (natDegree_restrict_le c p hc P d hP).trans_lt hSize
  refine ⟨binaryLift s r, binaryLift_totalDegree_le s r, fun t => ?_⟩
  change MvPolynomial.eval (fun i : Fin s => t ^ (2 ^ i.val)) (binaryLift s r) = _
  rw [← eval_momentRestrict, momentRestrict_binaryLift s r hr]
  exact eval_restrict c P t

/-- The outer clause experiment uses three forced nodes. Their target
points may coincide if a literal is repeated. -/
theorem exists_clause_moment_lift (a : Fin 3 → F) (ha : Function.Injective a)
    (x : Fin 3 → Fin m → F) (w : Fin m → F) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hSize : 3 * d < 2 ^ s) :
    ∃ U : MvPolynomial (Fin s) F, U.totalDegree ≤ s ∧
      (∀ t, MvPolynomial.eval (moment s t) U = MvPolynomial.eval (point a x w t) P) ∧
      ∀ i, MvPolynomial.eval (moment s (a i)) U = MvPolynomial.eval (x i) P := by
  obtain ⟨U, hU, hEval⟩ := exists_moment_lift (curve a x w) 3
    (fun j => natDegree_le_of_degree_le (degree_curve_le a ha x w j)) P hP
    (by simpa only [Nat.mul_comm] using hSize)
  refine ⟨U, hU, hEval, fun i => ?_⟩
  rw [hEval]
  change MvPolynomial.eval (point a x w (a i)) P = _
  rw [point_at_node a ha x w i]

/-- On the clause type, the inner curve runs through the designated
tested point and all three outer clause parameters. -/
def innerClausePoints (a : Fin 3 → F) (t : F) : Fin 4 → Fin s → F :=
  Fin.cases (moment s t) (fun i => moment s (a i))

theorem innerClause_restriction (a : Fin 3 → F) (t : F)
    (b : Fin 4 → F) (hb : Function.Injective b) (w : Fin s → F)
    (U : MvPolynomial (Fin s) F) (hU : U.totalDegree ≤ s) :
    let H := restrict (curve b (innerClausePoints a t) w) U
    H.natDegree ≤ 4 * s ∧ H.eval (b 0) = MvPolynomial.eval (moment s t) U ∧
      ∀ i : Fin 3, H.eval (b i.succ) = MvPolynomial.eval (moment s (a i)) U := by
  dsimp only
  have hEval (i : Fin 4) :
      (restrict (curve b (innerClausePoints a t) w) U).eval (b i) =
        MvPolynomial.eval (innerClausePoints a t i) U := by
    rw [eval_curve_restrict, point_at_node b hb]
  refine ⟨?_, hEval 0, fun i => hEval i.succ⟩
  simpa only [Nat.mul_comm] using
    (natDegree_curve_restrict_le b hb (innerClausePoints a t) w U hU)

end Papers.LowTotalDegree.ProjectionPCPFieldCurves
