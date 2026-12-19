module

public import Papers.LowTotalDegree.ProjectionPCPCurves
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! Degree and evaluation of multivariate answers restricted to the
actual sampled curves. Applies to outer degree-three curves and to the
degree-one and degree-four inner curves. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCurveRestriction

open Polynomial ProjectionPCPCurves
open scoped BigOperators

variable {F I : Type} [Field F]

def restrict (f : I → F[X]) : MvPolynomial I F →+* F[X] :=
  MvPolynomial.eval₂Hom Polynomial.C f

theorem eval_restrict (f : I → F[X]) (P : MvPolynomial I F) (t : F) :
    (restrict f P).eval t = MvPolynomial.eval (fun i => (f i).eval t) P := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C f P) = _
  rw [MvPolynomial.map_eval₂Hom]
  change MvPolynomial.eval₂Hom
      ((Polynomial.eval₂RingHom (RingHom.id F) t).comp Polynomial.C)
      (fun i => Polynomial.evalRingHom t (f i)) P = _
  rw [Polynomial.eval₂RingHom_comp_C]
  rfl

theorem natDegree_restrict_le [Finite I] (f : I → F[X]) (D : ℕ)
    (hf : ∀ i, (f i).natDegree ≤ D) (P : MvPolynomial I F) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    (restrict f P).natDegree ≤ d * D := by
  classical
  let _ := Fintype.ofFinite I
  rw [MvPolynomial.as_sum P, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [restrict, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hC := Polynomial.natDegree_C (P.coeff m)
  refine (Polynomial.natDegree_mul_le.trans ?_)
  rw [hC, zero_add]
  calc
    _ ≤ ∑ i, ((f i) ^ m i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i, m i * D := Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le_of_le _ (hf i)
    _ = (∑ i, m i) * D := by rw [Finset.sum_mul]
    _ ≤ d * D := Nat.mul_le_mul_right _ (by
      rw [← Finsupp.sum_fintype m (fun _ n => n) (fun _ => rfl)]
      exact (MvPolynomial.le_totalDegree hm).trans hP)

theorem eval_curve_restrict {p : ℕ} (nodes : Fin p → F) (points : Fin p → I → F)
    (noise : I → F) (P : MvPolynomial I F) (t : F) :
    (restrict (curve nodes points noise) P).eval t =
      MvPolynomial.eval (point nodes points noise t) P :=
  eval_restrict _ _ _

theorem natDegree_curve_restrict_le [Finite I] {p d : ℕ}
    (nodes : Fin p → F) (hNodes : Function.Injective nodes) (points : Fin p → I → F)
    (noise : I → F) (P : MvPolynomial I F) (hP : P.totalDegree ≤ d) :
    (restrict (curve nodes points noise) P).natDegree ≤ d * p :=
  natDegree_restrict_le _ _ (fun j => natDegree_le_of_degree_le
    (degree_curve_le nodes hNodes points noise j)) P d hP

end Papers.LowTotalDegree.ProjectionPCPCurveRestriction
