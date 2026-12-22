module

public import Papers.LowTotalDegree.BCSHalting.TraceCharacter
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Walsh inversion for the manuscript's trace pairing on extension-field
mask vectors. Coefficients may live in a noncommutative operator space. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TraceCharacter

open Finset

variable {F I : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype I]

noncomputable def vectorSign (a x : I → F) : ℝ := ∏ i, sign (a i) (x i)

theorem vectorSign_add (a x y : I → F) :
    vectorSign a (x + y) = vectorSign a x * vectorSign a y := by
  simp only [vectorSign, Pi.add_apply, sign_add, prod_mul_distrib]

theorem vectorSign_mul (a b x : I → F) :
    vectorSign a x * vectorSign b x = vectorSign (a + b) x := by
  simp only [vectorSign, Pi.add_apply, ← prod_mul_distrib, sign_mul]

theorem vectorSign_comm (a x : I → F) : vectorSign a x = vectorSign x a := by
  exact prod_congr rfl fun i _ => by rw [sign, sign, mul_comm]

variable [Fintype F]

open Classical in
theorem sum_vectorSign (a : I → F) :
    ∑ x, vectorSign a x = if a = 0 then (Fintype.card (I → F) : ℝ) else 0 := by
  classical
  have h := sum_prod_piFinset (univ : Finset F) (fun i x => sign (a i) x)
  simp only [Fintype.piFinset_univ] at h
  change (∑ x, vectorSign a x) = _ at h
  rw [h]
  simp_rw [sum_sign]
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact ha (funext hz)
    rw [ite_eq_right ha]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

open Classical in
theorem sum_vectorSign_pair (a b : I → F) :
    (∑ x, vectorSign a x * vectorSign b x) =
      if a = b then (Fintype.card (I → F) : ℝ) else 0 := by
  have h2 : (2 : F) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) F) (show (1 : ZMod 2) + 1 = 0 by decide)
    rw [map_add, map_one, map_zero] at h
    simpa only [one_add_one_eq_two] using h
  have hself (z : I → F) : z + z = 0 := by
    funext i
    change z i + z i = 0
    rw [← two_mul, h2, zero_mul]
  have he : a + b = 0 ↔ a = b := by
    constructor
    · intro h
      calc
        a = a + (b + b) := by rw [hself, add_zero]
        _ = b := by rw [← add_assoc, h, zero_add]
    · rintro rfl
      exact hself a
  simp only [vectorSign_mul, sum_vectorSign, he]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open Classical in
noncomputable def coeff (f : (I → F) → V) (a : I → F) : V :=
  ((Fintype.card (I → F) : ℝ)⁻¹) • ∑ x, vectorSign a x • f x

open Classical in
/-- Inversion does not use commutativity of multiplication on the value
space: it holds for any real module. -/
theorem invert (f : (I → F) → V) (x : I → F) :
    ∑ a, vectorSign a x • coeff f a = f x := by
  classical
  let n : ℝ := Fintype.card (I → F)
  have hn : n ≠ 0 := by
    have : Nonempty (I → F) := ⟨0⟩
    dsimp [n]
    exact_mod_cast (Fintype.card_ne_zero (α := I → F))
  change (∑ a, vectorSign a x • (n⁻¹ • ∑ y, vectorSign a y • f y)) = f x
  simp only [smul_smul, smul_sum]
  rw [sum_comm]
  simp only [← sum_smul]
  have h (y : I → F) :
      (∑ a, vectorSign a x * (n⁻¹ * vectorSign a y)) =
        (if x = y then n else 0) * n⁻¹ := by
    calc
      _ = ∑ a, (vectorSign x a * vectorSign y a) * n⁻¹ := by
        apply sum_congr rfl
        intro a _
        rw [vectorSign_comm a x, vectorSign_comm a y]
        ring
      _ = _ := by rw [← sum_mul, sum_vectorSign_pair]
  simp only [h, ite_mul, mul_inv_cancel₀ hn, zero_mul, ite_smul, one_smul,
    zero_smul, sum_ite_eq, mem_univ, ite_true]

open Classical in
/-- Ordered Parseval. Neither family has to commute, including between
different masks. This is the form needed for the Fourier effects. -/
theorem ordered_parseval {R : Type*} [Ring R] [Algebra ℝ R]
    (f g : (I → F) → R) :
    (∑ a, coeff f a * coeff g a) =
      ((Fintype.card (I → F) : ℝ)⁻¹) • ∑ x, f x * g x := by
  let t : ℝ := (Fintype.card (I → F) : ℝ)⁻¹
  have h (a : I → F) :
      coeff f a * coeff g a = t • ∑ x, (vectorSign a x • coeff f a) * g x := by
    change coeff f a * (t • ∑ x, vectorSign a x • g x) = _
    simp only [mul_smul_comm, mul_sum, smul_mul_assoc]
  simp only [h, ← smul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul, invert]

open Classical in
/-- Averaging along a translated mask matches Fourier indices without
interchanging any operator factors. -/
theorem shifted_pair {R : Type*} [Ring R] [Algebra ℝ R]
    (f g : (I → F) → R) (d : I → F) :
    ((Fintype.card (I → F) : ℝ)⁻¹) • ∑ x, f x * g (x + d) =
      ∑ a, vectorSign a d • (coeff f a * coeff g a) := by
  let t : ℝ := (Fintype.card (I → F) : ℝ)⁻¹
  have hx (x : I → F) :
      f x * g (x + d) =
        ∑ a, vectorSign a d • ((vectorSign a x • f x) * coeff g a) := by
    rw [← invert g (x + d)]
    simp only [vectorSign_add, mul_sum, mul_smul_comm, smul_mul_assoc, smul_smul]
    exact sum_congr rfl fun _ _ => by rw [mul_comm]
  change t • (∑ x, f x * g (x + d)) = _
  simp only [hx]
  rw [sum_comm]
  simp only [smul_sum]
  apply sum_congr rfl
  intro a _
  simp only [← smul_sum]
  rw [smul_comm t, ← sum_mul, ← smul_mul_assoc]
  rfl

open Classical in
/-- Ordered three-factor comparison identity for a mask shift and its
adjoint. The only condition on the maps is the exact trace-character
adjoint identity, instantiated by the manuscript's transpose. -/
theorem shifted_triple {J R : Type*} [Fintype J] [Ring R] [Algebra ℝ R]
    (f g : (I → F) → R) (q : (J → F) → R)
    (L : (I → F) → (J → F)) (T : (J → F) → (I → F)) (c : J → F)
    (hadj : ∀ a s, vectorSign a (T s) = vectorSign (L a) s) :
    ((Fintype.card (J → F) : ℝ)⁻¹) • ∑ s, vectorSign c s •
      ((((Fintype.card (I → F) : ℝ)⁻¹) • ∑ x, f x * g (x + T s)) * q s) =
      ∑ a, (coeff f a * coeff g a) * coeff q (L a + c) := by
  simp only [shifted_pair]
  simp only [sum_mul, smul_sum, smul_mul_assoc, smul_smul, hadj]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [← mul_sum, ← mul_smul_comm]
  congr 1
  rw [coeff, smul_sum]
  exact sum_congr rfl fun s _ => by
    rw [smul_smul, mul_comm (vectorSign c s), vectorSign_mul]

omit [Fintype F] in
theorem vectorSign_dotProduct (a x : I → F) :
    vectorSign a x = bitSign (Algebra.trace (ZMod 2) F (a ⬝ᵥ x)) := by
  have h (S : Finset I) :
      (∏ i ∈ S, sign (a i) (x i)) =
        bitSign (∑ i ∈ S, Algebra.trace (ZMod 2) F (a i * x i)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [bitSign]
    | insert i S hi ih =>
      simp only [prod_insert hi, sum_insert hi, ih, bitSign_add]
      rfl
  simpa only [vectorSign, dotProduct, map_sum] using h univ

omit [Fintype F] in
theorem vectorSign_transpose {J : Type*} [Fintype J]
    (L : Matrix J I F) (a : I → F) (s : J → F) :
    vectorSign a (L.transpose.mulVec s) = vectorSign (L.mulVec a) s := by
  rw [vectorSign_dotProduct, vectorSign_dotProduct, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]

open Classical in
/-- The actual transpose shift and affine frequency of the comparison row.
The ordered factors can be instantiated by any of the three conditional
observable families on the joint space. -/
theorem comparison_mask_identity {J R : Type*} [Fintype J] [Ring R] [Algebra ℝ R]
    (f g : (I → F) → R) (q : (J → F) → R) (L : Matrix J I F) (c : J → F) (r : F) :
    ((Fintype.card (J → F) : ℝ)⁻¹) • ∑ s, vectorSign (r • c) s •
      ((((Fintype.card (I → F) : ℝ)⁻¹) • ∑ x, f x * g (x + L.transpose.mulVec s)) *
        q s) =
      ∑ a, (coeff f a * coeff g a) * coeff q (L.mulVec a + r • c) :=
  shifted_triple f g q L.mulVec L.transpose.mulVec (r • c) (vectorSign_transpose L)

end Papers.LowTotalDegree.BCSHalting.TraceCharacter
