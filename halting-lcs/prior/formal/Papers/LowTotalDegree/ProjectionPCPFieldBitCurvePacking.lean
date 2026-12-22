module

public import Papers.LowTotalDegree.ProjectionPCPFieldSampler
import Mathlib.Tactic

/-! Every actually sampled private inner curve has an exact coefficient
packet of length five per coordinate. This avoids treating an arbitrary
polynomial-function question alphabet as a finite type. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitCurvePacking

open Finset Polynomial
open ProjectionPCPCurves ProjectionPCPFieldSampler

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}

abbrev CurveCode (F : Type) (s : ℕ) := Fin s → Fin 5 → F

def curveCode (f : Fin s → F[X]) : CurveCode F s := fun i z => (f i).coeff z.val

def decodeCurveCode (c : CurveCode F s) : Fin s → F[X] :=
  fun i => ∑ z : Fin 5, monomial z.val (c i z)

omit [Fintype F] [DecidableEq F] in
theorem decode_curveCode (f : Fin s → F[X]) (h : ∀ i, (f i).natDegree ≤ 4) :
    decodeCurveCode (curveCode f) = f := by
  funext i
  change (∑ z : Fin 5, monomial z.val ((f i).coeff z.val)) = f i
  rw [Fin.sum_univ_eq_sum_range (fun z => monomial z ((f i).coeff z))]
  exact ((f i).as_sum_range' 5 (by have := h i; omega)).symm

theorem innerCurve_degree (C : Config F m ℓ q) (j : Job F m ℓ) (t : F)
    (w : Fin s → F) (i : Fin s) : (innerCurve C j t w i).natDegree ≤ 4 := by
  have hd : (innerCurve C j t w i).natDegree ≤ innerCount j :=
    natDegree_le_of_degree_le
      (degree_curve_le (innerParameters C j) (innerParameters_injective C j)
        (innerTargets C j t) w i)
  apply hd.trans
  cases j <;> simp [innerCount]

theorem decode_sampled_innerCurve (C : Config F m ℓ q) (j : Job F m ℓ) (t : F)
    (w : Fin s → F) : decodeCurveCode (curveCode (innerCurve C j t w)) = innerCurve C j t w :=
  decode_curveCode _ (innerCurve_degree C j t w)

omit [Fintype F] [DecidableEq F] in
theorem curveCode_inj_of_degree (r t : Fin s → F[X])
    (hr : ∀ i, (r i).natDegree ≤ 4) (ht : ∀ i, (t i).natDegree ≤ 4)
    (h : curveCode r = curveCode t) : r = t := by
  have he := congrArg decodeCurveCode h
  rwa [decode_curveCode r hr, decode_curveCode t ht] at he

end Papers.LowTotalDegree.ProjectionPCPFieldBitCurvePacking

