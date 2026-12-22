module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
public import Papers.LowTotalDegree.BCSHalting.TracialBoundedExpectation
import Mathlib.Tactic

/-! The genuine coordinate lazy transition is transported through the
tracial quotient and its completion, including every fixed power. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTracialTransition

open Filter Matrix ALTMatrixSmoothing
open TracialMatrixQuotient TracialBoundedAlgebra TracialDenseBounds TracialBoundedExpectation
open TracialHilbertAction
open scoped Matrix.Norms.Frobenius Topology

variable {k : Type} [Fintype k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

abbrev Units := TracialUnitaryQuotient.Seqs dim

abbrev QuotUnits := TracialUnitaryQuotient.GroupQuotient (↑Ω : Filter ℕ) dim

def sequenceConj (u : Units dim) : BSeq dim →ₗ[ℂ] BSeq dim where
  toFun := conjugated dim u
  map_add' X Y := by
    simp only [conjugated, mul_add, add_mul]
  map_smul' c X := by
    simp only [conjugated, RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

def evaluate (i : ℕ) : BSeq dim →ₗ[ℂ] TracialMatrixQuotient.M dim i where
  toFun X := X.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_apply (i : ℕ) (X : BSeq dim) : evaluate dim i X = X.val i := rfl

theorem evaluate_conj (u : Units dim) (X : BSeq dim) (i : ℕ) :
    evaluate dim i (sequenceConj dim u X) = conjMap (u i) (evaluate dim i X) := rfl

def sequenceTransition (U : k → Units dim) : BSeq dim →ₗ[ℂ] BSeq dim :=
  (1 / 2 : ℂ) • LinearMap.id +
    ((4 * (Fintype.card k : ℝ))⁻¹ : ℂ) • ∑ g, (sequenceConj dim (U g) + sequenceConj dim (U g)⁻¹)

theorem evaluate_transition (U : k → Units dim) (X : BSeq dim) (i : ℕ) :
    evaluate dim i (sequenceTransition dim U X) =
      transition (fun g => U g i) (evaluate dim i X) := by
  rw [transition_apply]
  simp only [sequenceTransition, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, map_add, map_sum, map_smul, evaluate_conj,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp [Unitary.star_eq_inv]

def completedConj (u : Units dim) : L2 dim Ω →L[ℂ] L2 dim Ω :=
  (action dim Ω (MonoidHom.id (QuotUnits dim Ω))
    (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim u)).toContinuousLinearMap

theorem dense_sequenceConj (u : Units dim) (X : BSeq dim) :
    dense dim Ω (sequenceConj dim u X) = completedConj dim Ω u (dense dim Ω X) :=
  dense_conjugated dim Ω (MonoidHom.id (QuotUnits dim Ω))
    (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim u) u X rfl

def completedTransition (U : k → Units dim) : L2 dim Ω →L[ℂ] L2 dim Ω :=
  (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _ +
    ((4 * (Fintype.card k : ℝ))⁻¹ : ℂ) • ∑ g, (completedConj dim Ω (U g) +
      completedConj dim Ω (U g)⁻¹)

theorem dense_sequenceTransition (U : k → Units dim) (X : BSeq dim) :
    dense dim Ω (sequenceTransition dim U X) = completedTransition dim Ω U (dense dim Ω X) := by
  change denseLinear dim Ω (sequenceTransition dim U X) = _
  simp only [sequenceTransition, completedTransition, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply, map_add, map_sum, map_smul,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply]
  congr 1
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun g _ => ?_
  exact congrArg₂ (· + ·) (dense_sequenceConj dim Ω (U g) X)
    (dense_sequenceConj dim Ω (U g)⁻¹ X)

theorem evaluate_transition_power (U : k → Units dim) (d i : ℕ) (X : BSeq dim) :
    evaluate dim i ((sequenceTransition dim U ^ d) X) =
      (transition (fun g => U g i) ^ d) (evaluate dim i X) := by
  induction d with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ d ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [evaluate_transition, ih]

theorem dense_transition_power (U : k → Units dim) (d : ℕ) (X : BSeq dim) :
    dense dim Ω ((sequenceTransition dim U ^ d) X) =
      (completedTransition dim Ω U ^ d) (dense dim Ω X) := by
  induction d with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ d ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [dense_sequenceTransition, ih]

theorem fixed_power_norm_limit (U : k → Units dim) (a b : ℕ) (X : BSeq dim) :
    Tendsto (fun i => norm₂ dim i ((transition (fun g => U g i) ^ a) (X.val i) -
      (transition (fun g => U g i) ^ b) (X.val i))) Ω
      (𝓝 ‖(completedTransition dim Ω U ^ a) (dense dim Ω X) -
        (completedTransition dim Ω U ^ b) (dense dim Ω X)‖) := by
  have he (d i : ℕ) : ((sequenceTransition dim U ^ d) X).val i =
      (transition (fun g => U g i) ^ d) (X.val i) := evaluate_transition_power dim U d i X
  simpa only [he, dense_transition_power] using
    dense_dist_limit dim Ω ((sequenceTransition dim U ^ a) X) ((sequenceTransition dim U ^ b) X)

end Papers.LowTotalDegree.BCSHalting.ALTTracialTransition
