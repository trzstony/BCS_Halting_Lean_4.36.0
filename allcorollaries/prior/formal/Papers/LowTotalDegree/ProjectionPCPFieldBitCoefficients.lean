module

public import Papers.LowTotalDegree.ProjectionPCPFieldChecks
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Binary basis encoding of exactly the question-specific coefficient
vector. Auxiliary clause bits carry no influence on field evaluation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients

open Finset Polynomial ProjectionPCPFieldChecks
open scoped BigOperators

local notation "Bit" => ZMod 2

abbrev Index (d k : ℕ) (W : Type) := (Fin (d + 1) × Fin k) ⊕ W

variable {F : Type} [Field F] [Algebra Bit F] {d k s : ℕ} {W : Type}

variable (basis : F ≃ₗ[Bit] (Fin k → Bit))

def coeff (a : Index d k W → Bit) (i : Fin (d + 1)) : F :=
  basis.symm (fun r => a (.inl (i, r)))

theorem coeff_add (a b : Index d k W → Bit) (i : Fin (d + 1)) :
    coeff basis (a + b) i = coeff basis a i + coeff basis b i :=
  basis.symm.map_add _ _

theorem coeff_smul (b : Bit) (a : Index d k W → Bit) (i : Fin (d + 1)) :
    coeff basis (b • a) i = b • coeff basis a i :=
  basis.symm.map_smul b _

def polynomial (a : Index d k W → Bit) : F[X] :=
  ∑ i : Fin (d + 1), monomial i.val (coeff basis a i)

theorem polynomial_degree (a : Index d k W → Bit) : (polynomial basis a).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

def encodePolynomial (P : F[X]) (w : W → Bit) : Index d k W → Bit :=
  Sum.elim (fun p => basis (P.coeff p.1.val) p.2) w

theorem polynomial_encode (P : F[X]) (w : W → Bit) (hP : P.natDegree ≤ d) :
    polynomial basis (encodePolynomial (d := d) basis P w) = P := by
  have h (i : Fin (d + 1)) :
      coeff basis (encodePolynomial (d := d) basis P w) i = P.coeff i.val := by
    change basis.symm (basis (P.coeff i.val)) = P.coeff i.val
    exact basis.symm_apply_apply _
  simp only [polynomial, h, Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  exact (P.as_sum_range' (d + 1) (by omega)).symm

/-- Embed an answer in the preceding verifier's fixed finite alphabet,
padding the omitted coefficients with zero. -/
def paddedAnswer (a : Index d k W → Bit) : Answer F s :=
  fun i => (polynomial basis a).coeff i.val

theorem decode_paddedAnswer (a : Index d k W → Bit) (hd : d ≤ 4 * s) :
    decodeAnswer (paddedAnswer basis (s := s) a) = polynomial basis a := by
  let P := polynomial basis a
  have hP : P.natDegree ≤ 4 * s := (polynomial_degree basis a).trans hd
  change (∑ i : Fin (4 * s + 1), monomial i.val (P.coeff i.val)) = P
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  exact (P.as_sum_range' (4 * s + 1) (by omega)).symm

def fieldEval (z : F) : (Index d k W → Bit) →ₗ[Bit] F where
  toFun a := ∑ i : Fin (d + 1), coeff basis a i * z ^ i.val
  map_add' a b := by simp only [coeff_add, add_mul, sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply, coeff_smul, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Algebra.smul_def, mul_assoc]

theorem fieldEval_eq (z : F) (a : Index d k W → Bit) :
    fieldEval basis z a = (polynomial basis a).eval z := by
  change (∑ i : Fin (d + 1), coeff basis a i * z ^ i.val) =
    Polynomial.evalRingHom z (∑ i : Fin (d + 1), monomial i.val (coeff basis a i))
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  exact (Polynomial.eval_monomial (x := z)).symm

theorem fieldEval_surjective (z : F) :
    Function.Surjective (fieldEval (d := d) (W := W) basis z) := by
  intro y
  refine ⟨encodePolynomial basis (Polynomial.C y) (fun _ => 0), ?_⟩
  rw [fieldEval_eq, polynomial_encode _ _ _ (by simp), Polynomial.eval_C]

def binaryEval (z : F) : (Index d k W → Bit) →ₗ[Bit] (Fin k → Bit) :=
  basis.toLinearMap.comp (fieldEval basis z)

theorem binaryEval_surjective (z : F) :
    Function.Surjective (binaryEval (d := d) (W := W) basis z) :=
  basis.surjective.comp (fieldEval_surjective basis z)

theorem binaryEval_equal_iff (z : F) (a : Index d k W → Bit) (b : Fin k → Bit)
    (hd : d ≤ 4 * s) :
    b = binaryEval basis z a ↔
      (decodeAnswer (paddedAnswer basis (s := s) a)).eval z = basis.symm b := by
  rw [decode_paddedAnswer basis a hd, ← fieldEval_eq]
  exact ⟨fun h => (basis.symm_apply_eq.mpr h).symm,
    fun h => basis.symm_apply_eq.mp h.symm⟩

end Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients

