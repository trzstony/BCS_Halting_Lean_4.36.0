module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventDerivative
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! Exact derivative of the actual matrix trace potential along the
resolvent segment. This uses the verified affine resolvent derivative. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventPotentialDerivative

open Matrix ContinuousLinearMap ALTResolventDerivative
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ALTResolventDerivative

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def traceRe : Mat →L[ℝ] ℝ :=
  ((RCLike.reCLM (K := ℂ)).toLinearMap.comp (Matrix.traceLinearMap n ℝ ℂ)).toContinuousLinearMap

theorem traceRe_apply (X : Mat) : traceRe X = (Matrix.trace X).re := rfl

def potential (lam : ℝ) (S F u : Mat) (t : ℝ) : ℝ :=
  (Matrix.trace (affine lam S F t * u * resolvent lam S F t * u)).re - Fintype.card n

def potentialDrift (lam : ℝ) (S F u : Mat) (t : ℝ) : ℝ :=
  let D := resolvent lam S F t
  let A := affine lam S F t
  (Matrix.trace (F * u * D * u)).re - (Matrix.trace (F * D * (u * A * u) * D)).re

theorem potential_hasDerivAt (lam : ℝ) (S F u : Mat) (t : ℝ)
    (h : IsUnit (affine lam S F t)) :
    HasDerivAt (potential lam S F u) (potentialDrift lam S F u t) t := by
  let A := affine lam S F t
  let D := resolvent lam S F t
  have h1 := ((affine_hasDerivAt lam S F t).mul_const u).mul
    (resolvent_hasDerivAt lam S F t h)
  have h2 := (traceRe (n := n)).hasFDerivAt.comp_hasDerivAt t (h1.mul_const u)
  change HasDerivAt (fun x => (Matrix.trace
    (affine lam S F x * u * resolvent lam S F x * u)).re)
      (Matrix.trace ((F * u * D + A * u * (-(D * F * D))) * u)).re t at h2
  have hC : Matrix.trace (A * u * (D * F * D) * u) =
      Matrix.trace (F * D * (u * A * u) * D) := by
    have he : A * u * (D * F * D) * u = (A * u * D) * (F * D * u) := by noncomm_ring
    rw [he, Matrix.trace_mul_comm (A * u * D)]
    exact congrArg Matrix.trace (by noncomm_ring)
  have hR : (Matrix.trace ((F * u * D + A * u * (-(D * F * D))) * u)).re =
      potentialDrift lam S F u t := by
    simp only [potentialDrift, A, D, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.trace_add, Matrix.trace_neg, hC, Complex.add_re, Complex.neg_re, sub_eq_add_neg]
  rw [hR] at h2
  exact h2.sub_const (Fintype.card n : ℝ)

theorem potential_hasDerivAt_of_psd (lam : ℝ) (hL : 0 < lam) (S F u : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (potential lam S F u) (potentialDrift lam S F u t) t :=
  potential_hasDerivAt lam S F u t (affine_posDef lam hL S F hS hF t ht).isUnit

end Papers.LowTotalDegree.BCSHalting.ALTResolventPotentialDerivative
