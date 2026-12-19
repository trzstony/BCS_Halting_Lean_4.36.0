module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Differentiability of the genuine finite-matrix resolvent on the
positive affine segment of ALT Lemma 3.2. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventDerivative

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev M := Matrix n n ℂ

scoped instance (priority := 2000) matrixDerivativeAddGroup : AddCommGroup (M (n := n)) :=
  (inferInstance : NormedAddCommGroup (M (n := n))).toAddCommGroup

scoped instance (priority := 2000) matrixDerivativeModule : Module ℝ (M (n := n)) :=
  (NormedSpace.complexToReal : NormedSpace ℝ (M (n := n))).toModule

scoped instance (priority := 2000) matrixDerivativeTopology : TopologicalSpace (M (n := n)) :=
  (inferInstance : NormedAddCommGroup (M (n := n))).toMetricSpace.toUniformSpace.toTopologicalSpace

open scoped ALTResolventDerivative

def affine (lam : ℝ) (S F : M (n := n)) (t : ℝ) : M (n := n) :=
  lam • (1 : M (n := n)) + S + t • F

def resolvent (lam : ℝ) (S F : M (n := n)) (t : ℝ) : M (n := n) :=
  Ring.inverse (affine lam S F t)

omit [Fintype n] in
theorem affine_posDef (lam : ℝ) (hlam : 0 < lam) (S F : M (n := n))
    (hS : S.PosSemidef) (hF : F.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    (affine lam S F t).PosDef :=
  ((PosDef.one.smul hlam).add_posSemidef hS).add_posSemidef (hF.smul ht)

theorem affine_hasDerivAt (lam : ℝ) (S F : M (n := n)) (t : ℝ) :
    HasDerivAt (affine lam S F) F t := by
  have h : HasDerivAt (fun x : ℝ => x • F) F t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const F
  exact h.const_add (lam • (1 : M (n := n)) + S)

theorem resolvent_hasDerivAt (lam : ℝ) (S F : M (n := n)) (t : ℝ)
    (h : IsUnit (affine lam S F t)) :
    HasDerivAt (resolvent lam S F) (-(resolvent lam S F t * F * resolvent lam S F t)) t := by
  obtain ⟨u, hu⟩ := h
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hd := hi.comp_hasDerivAt t (affine_hasDerivAt lam S F t)
  change HasDerivAt (fun s => Ring.inverse (affine lam S F s))
    (-(Ring.inverse (affine lam S F t) * F * Ring.inverse (affine lam S F t))) t
  simpa only [Function.comp_def, neg_apply, mulLeftRight_apply, ← Ring.inverse_unit u, hu] using hd

theorem resolvent_hasDerivAt_nonneg (lam : ℝ) (hlam : 0 < lam) (S F : M (n := n))
    (hS : S.PosSemidef) (hF : F.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (resolvent lam S F) (-(resolvent lam S F t * F * resolvent lam S F t)) t :=
  resolvent_hasDerivAt lam S F t (affine_posDef lam hlam S F hS hF t ht).isUnit

end Papers.LowTotalDegree.BCSHalting.ALTResolventDerivative
