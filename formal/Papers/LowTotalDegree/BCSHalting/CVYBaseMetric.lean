module

public import Papers.LowTotalDegree.BCSHalting.CVYBitConcreteSoundness
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
public import Papers.LowTotalDegree.BCSHalting.TraceCharacter
public import CslibFrontier.Foundations.Quantum.Bell
import Mathlib.Tactic

/-! Normalized Hilbert--Schmidt identities and the actual maximally
entangled state appearing in the CVY bounded-length parity comparison. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset Cslib.Quantum StrategyMatrix TraceCharacter
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {D A B : Type} [Fintype D] [DecidableEq D] [Fintype A] [Fintype B]

local notation "Mat" => Matrix D D ℂ
local notation "Bip" => Matrix (D × D) (D × D) ℂ

def normTrace : Mat →ₗ[ℝ] ℝ :=
  ((Fintype.card D : ℝ)⁻¹) • Complex.reLm.comp (Matrix.traceLinearMap D ℝ ℂ)

omit [DecidableEq D] in
theorem normTrace_apply (X : Mat) : normTrace X = X.trace.re / Fintype.card D := by
  change (Fintype.card D : ℝ)⁻¹ * X.trace.re = _
  rw [div_eq_inv_mul]

def hsSq (X : Mat) : ℝ := ‖X‖ ^ 2 / Fintype.card D

theorem hsSq_eq (X : Mat) : hsSq X = normTrace (Xᴴ * X) := by
  rw [hsSq, normTrace_apply, PolarCornerError.norm_sq_gram]

theorem hsSq_nonneg (X : Mat) : 0 ≤ hsSq X := by
  unfold hsSq
  positivity

def maxDensity (D : Type) [Fintype D] [DecidableEq D] :
    Matrix (D × D) (D × D) ℂ :=
  Matrix.vecMulVec (maxEntangled D).ofLp (star (maxEntangled D).ofLp)

theorem maxDensity_psd : (maxDensity D).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem maxDensity_trace [Nonempty D] : (maxDensity D).trace = 1 := by
  rw [maxDensity, Matrix.trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, norm_maxEntangled]
  norm_num

theorem maxDensity_pairTrace (E F : Mat) :
    (((Eᵀ ⊗ₖ F) * maxDensity D).trace).re = normTrace (E * F) := by
  rw [maxDensity, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm,
    star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, transpose_transpose, normTrace_apply]
  exact Complex.div_natCast_re _ _

theorem normTrace_one [Nonempty D] : normTrace (1 : Mat) = 1 := by
  rw [normTrace_apply, trace_one, Complex.natCast_re]
  exact div_self (by positivity)

omit [DecidableEq D] in
theorem normTrace_adj (X : Mat) : normTrace Xᴴ = normTrace X := by
  simp only [normTrace_apply, trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem hsSq_unitary_sub [Nonempty D] (U V : unitary Mat) :
    hsSq ((U : Mat) - (V : Mat)) = 2 - 2 * normTrace ((U : Mat)ᴴ * (V : Mat)) := by
  have hu : (U : Mat)ᴴ * (U : Mat) = 1 := Unitary.star_mul_self_of_mem U.property
  have hv : (V : Mat)ᴴ * (V : Mat) = 1 := Unitary.star_mul_self_of_mem V.property
  have hUV : normTrace ((V : Mat)ᴴ * (U : Mat)) = normTrace ((U : Mat)ᴴ * (V : Mat)) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      normTrace_adj ((U : Mat)ᴴ * (V : Mat))
  rw [hsSq_eq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hu, hv]
  simp only [map_sub, normTrace_one, hUV]
  ring

theorem hsSq_left_unitary (U : unitary Mat) (X : Mat) :
    hsSq ((U : Mat) * X) = hsSq X := by
  have hu : (U : Mat)ᴴ * (U : Mat) = 1 := Unitary.star_mul_self_of_mem U.property
  rw [hsSq_eq, hsSq_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Mat)ᴴ, hu,
    Matrix.one_mul]

/-- The manuscript's normalized defect of the relator A⁻¹ B is its
squared Hilbert--Schmidt distance between the two unitary sides. -/
theorem hsSq_relator_unitary (U V : unitary Mat) :
    hsSq (((U⁻¹ * V : unitary Mat) : Mat) - 1) = hsSq ((U : Mat) - (V : Mat)) := by
  change hsSq (((U⁻¹ : unitary Mat) : Mat) * (V : Mat) - 1) = _
  have he : ((U⁻¹ : unitary Mat) : Mat) * (U : Mat) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  rw [← he, ← Matrix.mul_sub, hsSq_left_unitary]
  simp only [hsSq, norm_sub_rev]

def parityObservable (P : POVM A D) (p : A → ZMod 2) : Mat :=
  ∑ a, bitSign (p a) • P.effect a

theorem parityObservable_hermitian (P : POVM A D) (p : A → ZMod 2) :
    (parityObservable P p).IsHermitian := by
  unfold parityObservable
  change (∑ a, bitSign (p a) • P.effect a)ᴴ = _
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
    (P.posSemidef _).isHermitian.eq]

private theorem bitSign_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

open scoped Classical in
private theorem indicator_eq_sign (x y : ZMod 2) (r : ℝ) :
    2 * (if x ≠ y then r else 0) = r - bitSign x * bitSign y * r := by
  rcases bitSign_cases x with rfl | rfl <;> rcases bitSign_cases y with rfl | rfl <;>
    norm_num [bitSign, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide] <;> ring

/-- Four times actual parity disagreement on the maximally entangled state
is exactly two minus twice the normalized trace of the correlation. -/
theorem parityDisagreement_eq [Nonempty D] (P : POVM A D) (Q : POVM B D)
    (p : A → ZMod 2) (q : B → ZMod 2) :
    4 * prob (maxDensity D) (transposePOVM P) Q (fun a b => p a ≠ q b) =
      2 - 2 * normTrace (parityObservable P p * parityObservable Q q) := by
  classical
  have hmass : ∑ a, ∑ b, normTrace (P.effect a * Q.effect b) = 1 := by
    simp only [← map_sum, ← Matrix.mul_sum, Q.sum_effect, Matrix.mul_one, P.sum_effect,
      normTrace_one]
  have hcorr : normTrace (parityObservable P p * parityObservable Q q) =
      ∑ a, ∑ b, bitSign (p a) * bitSign (q b) * normTrace (P.effect a * Q.effect b) := by
    simp only [parityObservable, Matrix.sum_mul, Matrix.mul_sum, map_sum,
      smul_mul_smul_comm, map_smul, smul_eq_mul]
    exact Finset.sum_comm
  have hs : 2 * prob (maxDensity D) (transposePOVM P) Q (fun a b => p a ≠ q b) =
      1 - normTrace (parityObservable P p * parityObservable Q q) := by
    rw [← hmass, hcorr]
    unfold prob
    simp only [transposePOVM, maxDensity_pairTrace, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hm := indicator_eq_sign (p a) (q b) (normTrace (P.effect a * Q.effect b))
    by_cases hb : p a ≠ q b
    · simp only [ite_eq_left hb] at hm ⊢
      exact hm
    · simp only [ite_eq_right hb] at hm ⊢
      exact hm
  linarith

end Papers.LowTotalDegree.BCSHalting.CVYBase
