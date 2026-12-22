module

public import Papers.LowTotalDegree.BCSHalting.TraceFourierMeasurement
public import Papers.LowTotalDegree.BCSHalting.CVYBitSampler
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Mathlib.Tactic

/-! Exact Fourier measurement for the arbitrary-unitary parity relators
of the CVY bounded-length presentation. The PSD effects are T†T,
and the character observable is the original shifted-unitary average. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset Cslib.Quantum TraceCharacter
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

abbrev Bit := ZMod 2
abbrev Bits (I : Type) := I → Bit

variable {I D : Type} [Fintype I] [decI : DecidableEq I] [Fintype D] [DecidableEq D]

local notation "Mat" => Matrix D D ℂ

/-- Each accepted finite-dimensional unitary family gives the exact
normalized Fourier POVM, without dilation and without self-adjointness. -/
def fourierPOVM (U : Bits I → unitary Mat) : POVM (Bits I) D where
  effect a := (coeff (fun t => (U t : Mat)) a)ᴴ * coeff (fun t => (U t : Mat)) a
  posSemidef a := Matrix.posSemidef_conjTranspose_mul_self _
  sum_effect := by
    have hdec : decI = Classical.decEq I := Subsingleton.elim _ _
    subst decI
    classical
    change (∑ a, star (coeff (fun t => (U t : Mat)) a) * coeff (fun t => (U t : Mat)) a) = 1
    have hself (t : Bits I) : star (U t : Mat) * (U t : Mat) = 1 :=
      Unitary.star_mul_self_of_mem (U t).property
    rw [sum_fourierEffects (F := Bit) (I := I) (R := Mat) (fun t => (U t : Mat))]
    simp only [hself, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [inv_mul_cancel₀ (by positivity), one_smul]

omit [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem bitVectorSign (a p : Bits I) : vectorSign a p = bitSign (a ⬝ᵥ p) := by
  rw [vectorSign_dotProduct, Algebra.trace_self_apply]

/-- The manuscript's observable M_{i,p}, equal to the shifted-unitary
correlation even when every U_t is a general complex unitary. -/
def fourierObservable (U : Bits I → unitary Mat) (p : Bits I) : Mat :=
  ∑ a, bitSign (a ⬝ᵥ p) • (fourierPOVM U).effect a

def shiftUnitary (U : Bits I → unitary Mat) (t p : Bits I) : unitary Mat :=
  (U t)⁻¹ * U (t + p)

omit [Fintype I] [DecidableEq I] in
theorem shiftUnitary_apply (U : Bits I → unitary Mat) (t p : Bits I) :
    (shiftUnitary U t p : Mat) = (U t : Mat)ᴴ * (U (t + p) : Mat) := rfl

omit [Fintype D] [DecidableEq D] in
theorem expect_matrix_eq {T : Type} [Fintype T] (f : T → Mat) :
    (𝔼 t : T, f t) = ((Fintype.card T : ℝ)⁻¹) • ∑ t : T, f t := by
  rw [expect, card_univ]
  have h := nnratCast_smul_eq ℚ≥0 ℝ ((Fintype.card T : ℚ≥0)⁻¹) (∑ t : T, f t)
  simpa only [NNRat.cast_id, NNRat.cast_inv, NNRat.cast_natCast] using h

theorem fourierObservable_eq (U : Bits I → unitary Mat) (p : Bits I) :
    fourierObservable U p = 𝔼 t : Bits I, (shiftUnitary U t p : Mat) := by
  have hdec : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  classical
  unfold fourierObservable
  simp only [← bitVectorSign, fourierPOVM]
  have he := shifted_pair (fun t : Bits I => star (U t : Mat)) (fun t => (U t : Mat)) p
  simp_rw [← star_coeff (F := Bit) (R := Mat) (fun t => (U t : Mat))] at he
  rw [expect_matrix_eq]
  exact he.symm

theorem fourierObservable_zero (U : Bits I → unitary Mat) : fourierObservable U 0 = 1 := by
  unfold fourierObservable
  simp only [dotProduct_zero, bitSign, ite_true, one_smul, POVM.sum_effect]

/-- On a designated two-outcome question, a nonzero dual mask gives
exactly the Hermitian part of its generator. -/
theorem bitObservable_eq (U : Bits Unit → unitary Mat) (h0 : U 0 = 1) :
    fourierObservable U (fun _ => 1) =
      (1 / 2 : ℝ) • ((U (fun _ => 1) : Mat) + (U (fun _ => 1) : Mat)ᴴ) := by
  let e : Bit ≃ Bits Unit := (Equiv.funUnique Unit Bit).symm
  rw [fourierObservable_eq]
  rw [← Fintype.expect_equiv e _ _ (fun _ => rfl)]
  have hsum (f : Bit → Mat) : ∑ a : Bit, f a = f 0 + f 1 := by
    have he : (univ : Finset Bit) = {0, 1} := by
      ext x
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    rw [he, sum_insert (by decide : (0 : Bit) ∉ {(1 : Bit)}), sum_singleton]
  rw [expect_matrix_eq, hsum]
  simp only [ZMod.card, Nat.cast_ofNat, ← one_div]
  change (1 / 2 : ℝ) •
    ((shiftUnitary U (e 0) (fun _ => 1) : Mat) +
      (shiftUnitary U (e 1) (fun _ => 1) : Mat)) = _
  have he0 : e 0 = 0 := rfl
  have he1 : e 1 = fun _ => 1 := rfl
  have hadd : ((fun _ : Unit => (1 : Bit)) + fun _ => 1) = 0 := by
    funext x
    change (1 : Bit) + 1 = 0
    decide
  rw [he0, he1, shiftUnitary_apply, shiftUnitary_apply, zero_add, hadd, h0]
  simp

end Papers.LowTotalDegree.BCSHalting.CVYBase
