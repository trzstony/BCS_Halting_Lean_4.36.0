module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVAlgebra
public import Papers.LowTotalDegree.BCSHalting.EffectiveMatrixSOS
public import Papers.LowTotalDegree.BCSHalting.PerfectIncidence
public import Papers.LowTotalDegree.BCSHalting.BaseSchmidtPreparation
public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
import Mathlib.Tactic

/-! Kraus families from arbitrary finite unitaries, without rounding or
compression. The pure-vector strategy has exactly the normalized matrix
product laws used by the tracial-quotient rejection proof. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVKraus

open QuantumParallelRepetition Matrix EffectiveMatrixSOS
open BaseRestrictionGap (U)
open NonhyperlinearSVAlgebra (bit)
open scoped BigOperators ComplexOrder MatrixOrder Kronecker InnerProductSpace Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev M (n : Type) := Matrix n n ℂ

def halfBit (X : M n) (a : Bool) : M n := (1 / 2 : ℂ) • bit X a

private theorem square_bit_sum (X : M n) (h : Xᴴ * X = 1) :
    (1 - X)ᴴ * (1 - X) + (1 + X)ᴴ * (1 + X) =
      (4 : ℂ) • (1 : M n) := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, h]
  rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  abel

theorem halfBit_complete (X : M n) (h : Xᴴ * X = 1) :
    ∑ a : Bool, (halfBit X a)ᴴ * halfBit X a = 1 := by
  rw [Fintype.sum_bool]
  change ((1 / 2 : ℂ) • (1 - X))ᴴ * ((1 / 2 : ℂ) • (1 - X)) +
    ((1 / 2 : ℂ) • (1 + X))ᴴ * ((1 / 2 : ℂ) • (1 + X)) = 1
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [Matrix.conjTranspose_smul, hs, smul_mul_assoc, Matrix.mul_smul, smul_smul]
  rw [← smul_add, square_bit_sum X h, smul_smul]
  norm_num

theorem halfBit_adjoint (X : M n) (a : Bool) :
    (halfBit X a)ᴴ = halfBit Xᴴ a := by
  cases a <;> simp [halfBit, bit, Matrix.conjTranspose_smul]

theorem halfBit_complete_right (X : M n) (h : X * Xᴴ = 1) :
    ∑ a : Bool, halfBit X a * (halfBit X a)ᴴ = 1 := by
  have hs := halfBit_complete Xᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using h)
  simpa only [halfBit_adjoint, Matrix.conjTranspose_conjTranspose] using hs

structure Family (A : Type) [Fintype A] (n : Type) [Fintype n] [DecidableEq n] where
  operator : A → M n
  complete : ∑ a, (operator a)ᴴ * operator a = 1

def Family.toPOVM {A : Type} [Fintype A] (K : Family A n) : POVM A n where
  effect a := (K.operator a)ᴴ * K.operator a
  positive a := Matrix.posSemidef_conjTranspose_mul_self (K.operator a)
  complete := K.complete

def Family.compose {A B : Type} [Fintype A] [Fintype B]
    (K : Family A n) (P : Family B n) : Family (A × B) n where
  operator a := P.operator a.2 * K.operator a.1
  complete := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    apply Eq.trans _ K.complete
    apply Finset.sum_congr rfl
    intro a _
    rw [← Matrix.mul_sum]
    have h (b : B) : (P.operator b)ᴴ * (P.operator b * K.operator a) =
        ((P.operator b)ᴴ * P.operator b) * K.operator a := by rw [Matrix.mul_assoc]
    simp_rw [h, ← Matrix.sum_mul]
    rw [P.complete, one_mul]

def leftBinary (X : U n) : Family Bool n :=
  ⟨halfBit (X : M n), halfBit_complete _ (by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _)⟩

def rightBinary (X : U n) : Family Bool n where
  operator a := (halfBit (X : M n) a).transpose
  complete := by
    have h := halfBit_complete_right (X : M n) (by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.coe_mul_star_self _)
    rw [← Matrix.transpose_one, ← h, Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

def leftRow (X : Fin 3 → U n) : Family (Bool × Bool × Bool) n :=
  (leftBinary (X 0)).compose ((leftBinary (X 1)).compose (leftBinary (X 2)))

theorem leftRow_operator (X : Fin 3 → U n) (a : Bool × Bool × Bool) :
    (leftRow X).operator a =
      (1 / 8 : ℂ) • ((bit (X 2 : M n) a.2.2 * bit (X 1 : M n) a.2.1) * bit (X 0 : M n) a.1) := by
  change (halfBit (X 2 : M n) a.2.2 * halfBit (X 1 : M n) a.2.1) *
    halfBit (X 0 : M n) a.1 = _
  simp only [halfBit, smul_mul_assoc, Matrix.mul_smul, smul_smul]
  congr 1
  norm_num

def stateVec (D : M n) : EuclideanSpace ℂ (n × n) :=
  ((‖D‖ : ℂ)⁻¹) • EffectiveMatrixSOS.vec D

theorem stateVec_norm (D : M n) (hD : 0 < ‖D‖) : ‖stateVec D‖ = 1 := by
  rw [stateVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), EffectiveMatrixSOS.norm_vec, inv_mul_cancel₀ hD.ne']

private theorem act_vec (A D B : M n) :
    Matrix.toEuclideanCLM (n := n × n) (𝕜 := ℂ) (A ⊗ₖ B.transpose)
        (EffectiveMatrixSOS.vec D) =
      EffectiveMatrixSOS.vec (A * D * B) := by
  apply WithLp.ofLp_injective
  change (A ⊗ₖ B.transpose) *ᵥ Matrix.vec D.transpose =
    Matrix.vec (A * D * B).transpose
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem quadratic_gram {d : Type} [Fintype d] [DecidableEq d]
    (A : M d) (x : EuclideanSpace ℂ d) :
    quadraticExpectation (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (Aᴴ * A)) x =
      ‖Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) A x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  unfold quadraticExpectation
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (((Aᴴ * A) *ᵥ WithLp.ofLp x) ⬝ᵥ star (WithLp.ofLp x)).re =
    ((A *ᵥ WithLp.ofLp x) ⬝ᵥ star (A *ᵥ WithLp.ofLp x)).re
  rw [dotProduct_comm ((Aᴴ * A) *ᵥ WithLp.ofLp x), dotProduct_comm (A *ᵥ WithLp.ofLp x),
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def strategy (game : Game X Y A B) (D : M n) (hD : 0 < ‖D‖)
    (P : X → Family A n) (Q : Y → Family B n) : Strategy game :=
  pureVectorStrategy game (stateVec D) (stateVec_norm D hD)
    (fun x => (P x).toPOVM) (fun y => (Q y).toPOVM)

theorem outcome_eq (game : Game X Y A B) (D : M n) (hD : 0 < ‖D‖)
    (P : X → Family A n) (Q : Y → Family B n) (x : X) (y : Y) (a : A) (b : B)
    (K : M n) (hK : (Q y).operator b = K.transpose) :
    (strategy game D hD P Q).outcomeProbability x y a b =
      (‖(P x).operator a * D * K‖ / ‖D‖) ^ 2 := by
  rw [strategy, pureVectorStrategy_outcomeProbability]
  change quadraticExpectation (Matrix.toEuclideanCLM (n := n × n) (𝕜 := ℂ)
    ((((P x).operator a)ᴴ * (P x).operator a) ⊗ₖ (((Q y).operator b)ᴴ * (Q y).operator b)))
    (stateVec D) = _
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker, quadratic_gram, hK]
  simp only [stateVec, map_smul, act_vec, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), EffectiveMatrixSOS.norm_vec]
  rw [mul_comm, div_eq_mul_inv]

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVKraus
