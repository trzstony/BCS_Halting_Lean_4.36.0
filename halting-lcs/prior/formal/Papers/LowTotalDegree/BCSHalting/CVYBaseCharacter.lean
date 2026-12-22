module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseFourier
public import Papers.LowTotalDegree.BCSHalting.CVYBaseGeometry
public import Papers.LowTotalDegree.BCSHalting.CVYBaseMetric
import Mathlib.Tactic

/-! Same-dimensional character representation obtained from the
projectors returned by the CVY bit game's decoder. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset Cslib.Quantum TraceCharacter StrategyMatrix
open EndToEnd (IsProjPOVM)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {D : Type} [Fintype D] [DecidableEq D]
variable {k : ℕ}

local notation "Mat" => Matrix D D ℂ

/-- `π(v)` on exactly the decoder's matrix algebra. -/
def characterMatrix (P : POVM (Binary k) D) (v : Binary k) : Mat :=
  parityObservable P (fun a => a ⬝ᵥ v)

theorem characterMatrix_zero (P : POVM (Binary k) D) : characterMatrix P 0 = 1 := by
  simp only [characterMatrix, parityObservable, dotProduct_zero, bitSign, ite_true, one_smul,
    POVM.sum_effect]

theorem characterMatrix_selfAdjoint (P : POVM (Binary k) D) (v : Binary k) :
    (characterMatrix P v)ᴴ = characterMatrix P v :=
  parityObservable_hermitian P _

theorem characterMatrix_add (P : POVM (Binary k) D) (hP : IsProjPOVM P)
    (v w : Binary k) : characterMatrix P (v + w) = characterMatrix P v * characterMatrix P w := by
  classical
  have horth (a b : Binary k) (hn : a ≠ b) : P.effect a * P.effect b = 0 :=
    Round.orth_of_sum_one (fun x => ⟨(P.posSemidef x).isHermitian.eq, hP x⟩) P.sum_effect a b hn
  simp only [characterMatrix, parityObservable, ← bitVectorSign, vectorSign_add,
    Matrix.sum_mul, Matrix.mul_sum, smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [hP a]
  · intro b _ hb
    rw [horth b a hb, smul_zero]
  · exact fun h => (h (mem_univ a)).elim

private theorem binary_add_self (v : Binary k) : v + v = 0 := by
  funext i
  exact bit_add_self (v i)

theorem characterMatrix_unitary (P : POVM (Binary k) D) (hP : IsProjPOVM P)
    (v : Binary k) : characterMatrix P v ∈ unitary Mat := by
  have h : characterMatrix P v * characterMatrix P v = 1 := by
    rw [← characterMatrix_add P hP, binary_add_self, characterMatrix_zero]
  exact ⟨by change (characterMatrix P v)ᴴ * _ = 1; rwa [characterMatrix_selfAdjoint],
    by change characterMatrix P v * (characterMatrix P v)ᴴ = 1
       rwa [characterMatrix_selfAdjoint]⟩

/-- Exact group homomorphism, in the input dimension; no dilation
or subsequent projection is present in this construction. -/
def characterRep (P : POVM (Binary k) D) (hP : IsProjPOVM P) :
    Multiplicative (Binary k) →* unitary Mat where
  toFun v := ⟨characterMatrix P v.toAdd, characterMatrix_unitary P hP _⟩
  map_one' := Subtype.ext (characterMatrix_zero P)
  map_mul' v w := Subtype.ext (characterMatrix_add P hP v.toAdd w.toAdd)

theorem transposeProjective (P : POVM (Binary k) D) (hP : IsProjPOVM P) :
    IsProjPOVM (transposePOVM P) := by
  intro a
  change (P.effect a)ᵀ * (P.effect a)ᵀ = (P.effect a)ᵀ
  rw [← transpose_mul, hP a]

/-- The physical Alice projectors enter the representation transposed,
exactly as in the manuscript. -/
def physicalRep (P : POVM (Binary k) D) (hP : IsProjPOVM P) :
    Multiplicative (Binary k) →* unitary Mat :=
  characterRep (transposePOVM P) (transposeProjective P hP)

omit [DecidableEq D] in
theorem normTrace_mul_comm (X Y : Mat) : normTrace (X * Y) = normTrace (Y * X) := by
  simp only [normTrace_apply, Matrix.trace_mul_comm X Y]

private theorem parityObservable_bit (U : Bits Unit → unitary Mat) :
    parityObservable (fourierPOVM U) (fun b => b ()) =
      fourierObservable U (fun _ => 1) := by
  unfold parityObservable fourierObservable
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct, Fintype.sum_unique, mul_one]

private theorem dotProduct_standard (v : Binary k) (i : Fin k) :
    v ⬝ᵥ standard i = v i := by
  classical
  unfold dotProduct
  rw [Finset.sum_eq_single i]
  · rw [standard_apply_same, mul_one]
  · intro j _ h
    rw [standard_apply_other h, mul_zero]
  · exact fun h => (h (mem_univ i)).elim

/-- The designated generator's squared normalized Hilbert--Schmidt
error is exactly four times its original-space decoded bit error. -/
theorem physicalRep_bit_error [Nonempty D] (P : POVM (Binary k) D) (hP : IsProjPOVM P)
    (i : Fin k) (U : Bits Unit → unitary Mat) (hU : U 0 = 1) :
    hsSq ((U (fun _ => 1) : Mat) -
      (physicalRep P hP (Multiplicative.ofAdd (standard i)) : Mat)) =
      4 * prob (maxDensity D) P (fourierPOVM U) (fun a b => a i ≠ b ()) := by
  let Q := transposePOVM P
  let V := physicalRep P hP (Multiplicative.ofAdd (standard i))
  let X := U (fun _ => 1)
  have hp : transposePOVM Q = P := by
    cases P
    congr 1
  have hV : (V : Mat) = characterMatrix Q (standard i) := rfl
  have hV' : parityObservable Q (fun a => a i) = (V : Mat) := by
    simp only [hV, characterMatrix, dotProduct_standard]
  have hVh : (V : Mat)ᴴ = (V : Mat) := by
    rw [hV, characterMatrix_selfAdjoint]
  have hr := parityDisagreement_eq Q (fourierPOVM U) (fun a => a i) (fun b => b ())
  rw [hp, hV', parityObservable_bit, bitObservable_eq U hU] at hr
  rw [hsSq_unitary_sub X V, hr]
  have ht : normTrace ((V : Mat) * (X : Mat)) = normTrace ((X : Mat)ᴴ * (V : Mat)) := by
    rw [← normTrace_adj ((V : Mat) * (X : Mat)), conjTranspose_mul, hVh]
  rw [Matrix.mul_smul, Matrix.mul_add, map_smul, map_add, smul_eq_mul, ht,
    normTrace_mul_comm (V : Mat) ((X : Mat)ᴴ)]
  ring

end Papers.LowTotalDegree.BCSHalting.CVYBase
