module
public import Papers.LowTotalDegree.BCSHalting.EJKassabovMonomials
public import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic

/-! Reversal of the words of the actual free binary algebra is an
involutive ring anti-isomorphism, not an assumed coefficient symmetry. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovWordReversal
open MulOpposite EJKassabovMonomials
variable {X : Type}

abbrev A (X : Type) := FreeAlgebra (ZMod 2) X

def reverseHom : A X →ₐ[ZMod 2] (A X)ᵐᵒᵖ :=
  FreeAlgebra.lift (ZMod 2) (fun x => op (FreeAlgebra.ι (ZMod 2) x))

def reverseWord (a : A X) : A X :=
  unop (reverseHom a)

@[simp] theorem reverseWord_zero : reverseWord (0 : A X) = 0 := by
  simp [reverseWord]

@[simp] theorem reverseWord_one : reverseWord (1 : A X) = 1 := by
  simp [reverseWord]

@[simp] theorem reverseWord_add (a b : A X) :
    reverseWord (a + b) = reverseWord a + reverseWord b := by
  simp [reverseWord]

@[simp] theorem reverseWord_mul (a b : A X) :
    reverseWord (a * b) = reverseWord b * reverseWord a := by
  simp [reverseWord]

@[simp] theorem reverseWord_ι (x : X) :
    reverseWord (FreeAlgebra.ι (ZMod 2) x) = FreeAlgebra.ι (ZMod 2) x := by
  simp [reverseWord, reverseHom]

theorem reverseWord_scalar (r : ZMod 2) :
    reverseWord (algebraMap (ZMod 2) (A X) r) = algebraMap (ZMod 2) (A X) r := by
  rw [reverseWord, AlgHom.commutes]
  rfl

theorem reverseWord_involutive : Function.Involutive (reverseWord (X := X)) := by
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [reverseWord_scalar, reverseWord_scalar]
  | grade1 x => simp only [reverseWord_ι]
  | mul a b ha hb => simp only [reverseWord_mul, ha, hb]
  | add a b ha hb => simp only [reverseWord_add, ha, hb]

theorem reverseWord_monomial (w : List X) : reverseWord (monomial w) = monomial w.reverse := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [monomial_cons, reverseWord_mul, reverseWord_ι, ih, List.reverse_cons, monomial_append,
      monomial_cons, monomial_nil, mul_one]

def reverseEquiv : A X ≃+* (A X)ᵐᵒᵖ where
  __ := reverseHom.toRingHom
  invFun a := reverseWord a.unop
  left_inv a := reverseWord_involutive a
  right_inv a := unop_injective (reverseWord_involutive a.unop)

end Papers.LowTotalDegree.BCSHalting.EJKassabovWordReversal
