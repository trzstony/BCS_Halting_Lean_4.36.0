module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-! The exact two doubling gadgets in Slofstra, arXiv:1703.08618v2,
Lemma 4.4 and equation (4.1). The coefficients are kept in an arbitrary
star ring so that the second doubling can be applied to the first one. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseSlofstraForward

open Matrix

variable {R : Type*} [Ring R]

abbrev Blocks (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- A block diagonal pair. -/
def diag (a b : R) : Blocks R := !![a, 0; 0, b]

/-- A block anti-diagonal pair. -/
def off (a b : R) : Blocks R := !![0, a; b, 0]

@[simp] theorem diag_one : diag (1 : R) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

@[simp] theorem diag_mul_diag (a b c d : R) :
    diag a b * diag c d = diag (a * c) (b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem diag_mul_off (a b c d : R) :
    diag a b * off c d = off (a * c) (b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, off, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem off_mul_diag (a b c d : R) :
    off a b * diag c d = off (a * d) (b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, off, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem off_mul_off (a b c d : R) :
    off a b * off c d = diag (a * d) (b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, off, Matrix.mul_apply, Fin.sum_univ_two]

variable [StarRing R]

@[simp] theorem diag_star (a b : R) : star (diag a b) = diag (star a) (star b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.star_apply]

@[simp] theorem off_star (a b : R) : star (off a b) = off (star b) (star a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off, Matrix.star_apply]

/-- Embedding that duplicates every original operator over the two blocks. -/
@[simps]
def double : R →+* Blocks R where
  toFun a := diag a a
  map_one' := diag_one
  map_mul' a b := (diag_mul_diag a a b b).symm
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]

/-- A reflection here includes the identity. -/
def IsReflection (a : R) : Prop := star a = a ∧ a * a = 1

theorem reflect_one : IsReflection (1 : R) := ⟨star_one _, one_mul _⟩

theorem reflect_diag {a b : R} (ha : IsReflection a) (hb : IsReflection b) :
    IsReflection (diag a b) := by
  exact ⟨by rw [diag_star, ha.1, hb.1], by rw [diag_mul_diag, ha.2, hb.2, diag_one]⟩

theorem reflect_off {a b : R} (hs : star a = b) (ht : star b = a)
    (ha : a * b = 1) (hb : b * a = 1) :
    IsReflection (off a b) := by
  exact ⟨by rw [off_star, hs, ht], by rw [off_mul_off, ha, hb, diag_one]⟩

theorem reflect_off_same {a : R} (ha : IsReflection a) :
    IsReflection (off a a) :=
  reflect_off ha.1 ha.1 ha.2 ha.2

theorem reflect_mul {a b : R} (ha : IsReflection a) (hb : IsReflection b)
    (hc : Commute a b) : IsReflection (a * b) := by
  refine ⟨by rw [star_mul, ha.1, hb.1, hc.eq], ?_⟩
  rw [hc.symm.mul_mul_mul_comm, ha.2, hb.2, one_mul]

theorem reflect_conjugate {a b : R} (ha : IsReflection a) (hb : IsReflection b) :
    IsReflection (a * b * a) := by
  refine ⟨by simp only [star_mul, ha.1, hb.1, mul_assoc], ?_⟩
  calc
    (a * b * a) * (a * b * a) = a * (b * ((a * a) * b)) * a := by
      simp only [mul_assoc]
    _ = 1 := by rw [ha.2, one_mul, hb.2, mul_one, ha.2]

/-- A homogeneous length-three row with three involutive reflections and
ordered product equal to the identity automatically has all commuting pairs. -/
theorem triple_commute {a b c : R} (ha : IsReflection a) (hb : IsReflection b)
    (hc : IsReflection c) (h : a * b * c = 1) :
    Commute a b ∧ Commute a c ∧ Commute b c := by
  have hab : a * b = c := by
    calc
      _ = ((a * b) * c) * c := by rw [mul_assoc, hc.2, mul_one]
      _ = _ := by rw [h, one_mul]
  have hba : b * a = c := by simpa only [star_mul, ha.1, hb.1, hc.1] using congrArg star hab
  have hh : Commute a b := hab.trans hba.symm
  exact ⟨hh, hab ▸ (Commute.refl a).mul_right hh,
    hab ▸ hh.symm.mul_right (Commute.refl b)⟩

/-- The seven fresh reflections in Slofstra's six-row conjugacy gadget. -/
def sixAncilla (a b c : R) (i : Fin 7) : Blocks R :=
  ![off a a, off 1 1, off b b, off (b * a) (a * b),
    diag (b * a * b) a, diag (b * c) 1, diag b c] i

theorem sixAncilla_reflection {a b c : R} (ha : IsReflection a) (hb : IsReflection b)
    (hc : IsReflection c) (hbc : Commute b c) (i : Fin 7) :
    IsReflection (sixAncilla a b c i) := by
  have hab : (a * b) * (b * a) = 1 := by
    rw [← mul_assoc (a * b) b a, mul_assoc a b b, hb.2, mul_one, ha.2]
  have hba : (b * a) * (a * b) = 1 := by
    rw [← mul_assoc (b * a) a b, mul_assoc b a a, ha.2, mul_one, hb.2]
  fin_cases i
  · exact reflect_off_same ha
  · exact reflect_off_same reflect_one
  · exact reflect_off_same hb
  · exact reflect_off (by rw [star_mul, ha.1, hb.1])
      (by rw [star_mul, ha.1, hb.1]) hba hab
  · exact reflect_diag (reflect_conjugate hb ha) ha
  · exact reflect_diag (reflect_mul hb hc hbc) reflect_one
  · exact reflect_diag hb hc

/-- Slots of the six new rows. The three original positions use doubled matrices. -/
def sixRow (a b c : R) (i : Fin 6) (j : Fin 3) : Blocks R :=
  let y := sixAncilla a b c
  ![![diag a a, y 0, y 1], ![diag b b, y 1, y 2], ![y 2, y 3, y 4],
    ![diag a a, y 4, y 5], ![diag c c, y 5, y 6], ![y 0, y 3, y 6]] i j

theorem sixRow_reflection {a b c : R} (ha : IsReflection a) (hb : IsReflection b)
    (hc : IsReflection c) (hbc : Commute b c) (i : Fin 6) (j : Fin 3) :
    IsReflection (sixRow a b c i j) := by
  fin_cases i <;> fin_cases j
  · exact reflect_diag ha ha
  · exact sixAncilla_reflection ha hb hc hbc 0
  · exact sixAncilla_reflection ha hb hc hbc 1
  · exact reflect_diag hb hb
  · exact sixAncilla_reflection ha hb hc hbc 1
  · exact sixAncilla_reflection ha hb hc hbc 2
  · exact sixAncilla_reflection ha hb hc hbc 2
  · exact sixAncilla_reflection ha hb hc hbc 3
  · exact sixAncilla_reflection ha hb hc hbc 4
  · exact reflect_diag ha ha
  · exact sixAncilla_reflection ha hb hc hbc 4
  · exact sixAncilla_reflection ha hb hc hbc 5
  · exact reflect_diag hc hc
  · exact sixAncilla_reflection ha hb hc hbc 5
  · exact sixAncilla_reflection ha hb hc hbc 6
  · exact sixAncilla_reflection ha hb hc hbc 0
  · exact sixAncilla_reflection ha hb hc hbc 3
  · exact sixAncilla_reflection ha hb hc hbc 6

private theorem sixRow_products {a b c : R} (ha : IsReflection a) (hb : IsReflection b)
    (hc : IsReflection c) (hbc : Commute b c) (h : a * b * a = c) (i : Fin 6) :
    sixRow a b c i 0 * sixRow a b c i 1 * sixRow a b c i 2 = 1 := by
  have h₀ : (b * (a * b)) * (b * a * b) = 1 := by
    rw [← mul_assoc b a b]
    exact (reflect_conjugate hb ha).2
  have h₁ : a * (b * a * b) = c * b := by rw [← mul_assoc a (b * a) b, ← mul_assoc a b a, h]
  have h₂ : (c * b) * (b * c) = 1 := by
    rw [← mul_assoc (c * b) b c, mul_assoc c b b, hb.2, mul_one, hc.2]
  have h₃ : c * (b * c) = b := by rw [← mul_assoc, ← hbc.eq, mul_assoc, hc.2, mul_one]
  have h₄ : b * (b * a) = a := by rw [← mul_assoc, hb.2, one_mul]
  have h₅ : a * (a * b) = b := by rw [← mul_assoc, ha.2, one_mul]
  have h₆ : a * (b * a) = c := by rw [← mul_assoc, h]
  fin_cases i
  all_goals
    simp [sixRow, sixAncilla, ha.2, hb.2, hc.2, h₀, h₁, h₂, h₃, h₄, h₅, h₆]

/-- Exact forward half of Slofstra's equation (4.1), on one shared doubled
space. Its hypothesis is exactly the one imposed by the nice presentation. -/
theorem sixRow_valid {a b c : R} (ha : IsReflection a) (hb : IsReflection b)
    (hc : IsReflection c) (hbc : Commute b c) (h : a * b * a = c) (i : Fin 6) :
    let U := sixRow a b c i
    (∀ j, IsReflection (U j)) ∧ U 0 * U 1 * U 2 = 1 ∧
      ∀ j k, Commute (U j) (U k) := by
  dsimp
  refine ⟨sixRow_reflection ha hb hc hbc i, sixRow_products ha hb hc hbc h i, ?_⟩
  obtain ⟨p, q, r⟩ := triple_commute (sixRow_reflection ha hb hc hbc i 0)
    (sixRow_reflection ha hb hc hbc i 1) (sixRow_reflection ha hb hc hbc i 2)
    (sixRow_products ha hb hc hbc h i)
  intro j k
  fin_cases j <;> fin_cases k <;>
    first | exact Commute.refl _ | exact p | exact q | exact r |
      exact p.symm | exact q.symm | exact r.symm

section Nice

/-- First block component for the nice-presentation construction. -/
def niceY (a : R) : Blocks R := diag a 1

/-- Second block component for the nice-presentation construction. -/
def niceZ (a : R) : Blocks R := diag 1 a

/-- The operator for the fresh letter w, using the off-diagonal blocks. -/
def niceW (a : R) : Blocks R := off a a

/-- The one shared exchange involution in the nice-presentation construction. -/
def niceF : Blocks R := off 1 1

theorem nice_reflections {a : R} (ha : IsReflection a) :
    IsReflection (double a) ∧ IsReflection (niceY a) ∧ IsReflection (niceZ a) ∧
      IsReflection (niceW a) ∧ IsReflection (niceF (R := R)) :=
  ⟨reflect_diag ha ha, reflect_diag ha reflect_one, reflect_diag reflect_one ha,
    reflect_off_same ha, reflect_off_same reflect_one⟩

omit [StarRing R] in
theorem niceY_niceZ (a : R) : niceY a * niceZ a = double a := by
  simp [niceY, niceZ, double]

omit [StarRing R] in
theorem niceF_niceW (a : R) : niceF * niceW a = double a := by
  simp [niceF, niceW, double]

omit [StarRing R] in
theorem niceF_conj (a : R) : niceF * niceY a * niceF = niceZ a := by
  simp [niceF, niceY, niceZ]

omit [StarRing R] in
theorem niceY_commute_niceZ (a b : R) : Commute (niceY a) (niceZ b) := by
  change niceY a * niceZ b = niceZ b * niceY a
  simp [niceY, niceZ]

theorem niceW_conj {a b c : R} (ha : IsReflection a) (h : a * b * a = c) :
    niceW a * niceY b * niceW a = niceZ c := by
  simp [niceW, niceY, niceZ, ha.2, h]

end Nice

section Reverse

variable {G : Type*} [Monoid G]

/-- Exact recovery of the original conjugacy from the nice presentation.
The proof is a monoid identity, so it applies directly in a presented group. -/
theorem nice_reverse (x y z f w y₀ y₁ z₀ z₁ : G) (hf : f * f = 1)
    (hw : w * w = 1) (hc : Commute f w)
    (hx : x = f * w) (hy : y = y₀ * y₁) (hz : z = z₀ * z₁)
    (hfy : f * y₀ * f = y₁) (hfz : f * z₀ * f = z₁)
    (hwz : w * y₀ * w = z₁) : x * y * x = z := by
  have hff (a : G) : f * (f * a * f) * f = a := by
    calc
      _ = (f * f) * a * (f * f) := by simp only [mul_assoc]
      _ = _ := by rw [hf, one_mul, mul_one]
  have hfz' : f * z₁ * f = z₀ := by rw [← hfz, hff]
  have hwz' : w * y₁ * w = z₀ := by
    calc
      _ = (w * f) * y₀ * (f * w) := by rw [← hfy]; simp only [mul_assoc]
      _ = (f * w) * y₀ * (w * f) := congrArg₂ (fun l r => l * y₀ * r) hc.eq.symm hc.eq
      _ = f * (w * y₀ * w) * f := by simp only [mul_assoc]
      _ = _ := by rw [hwz, hfz']
  calc
    _ = (f * w) * (y₀ * y₁) * (w * f) := by
      rw [hx, hy]
      exact congrArg (fun r => (f * w) * (y₀ * y₁) * r) hc.eq
    _ = f * ((w * y₀ * w) * (w * y₁ * w)) * f := by
      simp only [mul_assoc, show w * (w * (y₁ * (w * f))) = y₁ * (w * f) by
        rw [← mul_assoc w w, hw, one_mul]]
    _ = f * (z₁ * z₀) * f := by rw [hwz, hwz']
    _ = (f * z₁ * f) * (f * z₀ * f) := by
      simp only [mul_assoc, show f * (f * (z₀ * f)) = z₀ * f by
        rw [← mul_assoc f f, hf, one_mul]]
    _ = _ := by rw [hfz, hfz', hz]

end Reverse

end Papers.LowTotalDegree.BCSHalting.BaseSlofstraForward
