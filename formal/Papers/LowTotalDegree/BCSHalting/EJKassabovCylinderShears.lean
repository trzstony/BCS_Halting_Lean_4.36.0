module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovMonomials
public import Papers.LowTotalDegree.BCSHalting.EJKassabovCylinder
import Mathlib.Tactic

/-! Exact row and column shear covariance on finite monomial
cylinders. A generator coefficient on a shear consumes one letter
from the cutoff because the added monomial is prefixed or suffixed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderShears

open EJKassabovCylinder EJKassabovRectangularAction EJKassabovMonomials
open CorrectedCodeMatrixAction HilbertSubgroupProjection

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev RingA (X : Type) := FreeAlgebra (ZMod 2) X
abbrev EL (I J X : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :=
  elementary (I ⊕ J) (RingA X)

def translation (i : I) (j : J) (w : List X) : EL I J X :=
  upper (Matrix.single i j (monomial w))

abbrev Character (I J X : Type) (N : ℕ) := I → J → WordsBelow X N → Bool

def HasCharacter (U : EL I J X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (r : Character I J X N) (v : H) : Prop :=
  ∀ i j (w : WordsBelow X N), U (translation i j w.val) v = sign (r i j w) • v

def takeMore {m n : ℕ} (h : m ≤ n) (w : WordsBelow X m) : WordsBelow X n :=
  ⟨w.val, lt_of_lt_of_le w.property h⟩

def prefixMore (x : X) {n : ℕ} (w : WordsBelow X n) : WordsBelow X (n + 1) :=
  ⟨x :: w.val, by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using w.property⟩

def suffixMore (x : X) {n : ℕ} (w : WordsBelow X n) : WordsBelow X (n + 1) :=
  ⟨w.val ++ [x], by
    simpa only [List.length_append, List.length_cons, List.length_nil, zero_add,
      Nat.add_lt_add_iff_right] using w.property⟩

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem root_inverse_eq_self {K : Type} [Fintype K] [DecidableEq K]
    (i j : K) (hij : i ≠ j) (a : RingA X) :
    (root i j hij a)⁻¹ = root i j hij a := by
  have he : root i j hij a * root i j hij a = 1 := by
    rw [← root_add, CharTwo.add_self_eq_zero, root_zero]
  exact inv_eq_of_mul_eq_one_right he

private theorem act_transport (U : EL I J X →* H ≃ₗᵢ[ℝ] H)
    (s t : EL I J X) (hs : s⁻¹ = s) (v : H) :
    U t (U s v) = U s (U (s * t * s⁻¹) v) := by
  have he : t * s = s * (s * t * s⁻¹) := by
    calc
      _ = s * (s⁻¹ * t * s) := by group
      _ = s * (s * t * s) := by rw [hs]
      _ = _ := by rw [hs]
  rw [← act_mul, ← act_mul, he]

set_option maxHeartbeats 600000 in
-- The explicit transport elaborates matrix roots and nested character subtype indices.
theorem row_character_shear (U : EL I J X →* H ≃ₗᵢ[ℝ] H)
    (i j : I) (hij : i ≠ j) (x : X) (n : ℕ) (r : Character I J X (n + 1))
    (v : H) (hv : HasCharacter U (n + 1) r v) :
    HasCharacter U n (fun k l w =>
      if k = j then r k l (takeMore (Nat.le_succ n) w) ^^ r i l (prefixMore x w)
      else r k l (takeMore (Nat.le_succ n) w))
      (U (root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij)
        (FreeAlgebra.ι (ZMod 2) x)) v) := by
  let s := root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij)
    (FreeAlgebra.ι (ZMod 2) x)
  intro k l w
  have ht := act_transport U s (translation k l w.val)
    (root_inverse_eq_self _ _ _ _) v
  change U (translation k l w.val) (U s v) = _
  rw [ht]
  by_cases hk : k = j
  · subst k
    have he := row_shear_single_at i j hij l (FreeAlgebra.ι (ZMod 2) x) (monomial w.val)
    change s * translation j l w.val * s⁻¹ =
      translation j l w.val * translation i l (x :: w.val) at he
    rw [he, act_mul]
    have h₁ : U (translation j l w.val) v = sign (r j l (takeMore (Nat.le_succ n) w)) • v :=
      hv j l (takeMore (Nat.le_succ n) w)
    have h₂ : U (translation i l (x :: w.val)) v = sign (r i l (prefixMore x w)) • v :=
      hv i l (prefixMore x w)
    rw [h₂, map_smul, h₁, map_smul, map_smul, smul_smul]
    simp only [ite_true, sign_xor, s]
    rw [mul_comm]
  · have he := row_shear_single_away i j k hij (Ne.symm hk) l
      (FreeAlgebra.ι (ZMod 2) x) (monomial w.val)
    change s * translation k l w.val * s⁻¹ = translation k l w.val at he
    have h₁ : U (translation k l w.val) v = sign (r k l (takeMore (Nat.le_succ n) w)) • v :=
      hv k l (takeMore (Nat.le_succ n) w)
    rw [he, h₁, map_smul]
    simp only [ite_eq_right hk, s]

set_option maxHeartbeats 600000 in
-- The explicit transport elaborates matrix roots and nested character subtype indices.
theorem column_character_shear (U : EL I J X →* H ≃ₗᵢ[ℝ] H)
    (i j : J) (hij : i ≠ j) (x : X) (n : ℕ) (r : Character I J X (n + 1))
    (v : H) (hv : HasCharacter U (n + 1) r v) :
    HasCharacter U n (fun k l w =>
      if l = i then r k l (takeMore (Nat.le_succ n) w) ^^ r k j (suffixMore x w)
      else r k l (takeMore (Nat.le_succ n) w))
      (U (root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij)
        (FreeAlgebra.ι (ZMod 2) x)) v) := by
  let s := root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij)
    (FreeAlgebra.ι (ZMod 2) x)
  intro k l w
  have ht := act_transport U s (translation k l w.val)
    (root_inverse_eq_self _ _ _ _) v
  change U (translation k l w.val) (U s v) = _
  rw [ht]
  by_cases hl : l = i
  · subst l
    have he := column_shear_single_at i j hij k (FreeAlgebra.ι (ZMod 2) x) (monomial w.val)
    have hm : monomial (w.val ++ [x]) = monomial w.val * FreeAlgebra.ι (ZMod 2) x := by
      rw [monomial_append, monomial_cons, monomial_nil, mul_one]
    change s * translation k i w.val * s⁻¹ =
      translation k i w.val * upper (Matrix.single k j (monomial w.val * FreeAlgebra.ι _ x)) at he
    rw [← hm] at he
    change _ = translation k i w.val * translation k j (w.val ++ [x]) at he
    rw [he, act_mul]
    have h₁ : U (translation k i w.val) v = sign (r k i (takeMore (Nat.le_succ n) w)) • v :=
      hv k i (takeMore (Nat.le_succ n) w)
    have h₂ : U (translation k j (w.val ++ [x])) v = sign (r k j (suffixMore x w)) • v :=
      hv k j (suffixMore x w)
    rw [h₂, map_smul, h₁, map_smul, map_smul, smul_smul]
    simp only [ite_true, sign_xor, s]
    rw [mul_comm]
  · have he := column_shear_single_away i j l hij hl k
      (FreeAlgebra.ι (ZMod 2) x) (monomial w.val)
    change s * translation k l w.val * s⁻¹ = translation k l w.val at he
    have h₁ : U (translation k l w.val) v = sign (r k l (takeMore (Nat.le_succ n) w)) • v :=
      hv k l (takeMore (Nat.le_succ n) w)
    rw [he, h₁, map_smul]
    simp only [ite_eq_right hl, s]

end Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderShears
