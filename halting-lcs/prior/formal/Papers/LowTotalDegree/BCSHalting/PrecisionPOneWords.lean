module

public import Papers.LowTotalDegree.BCSHalting.PrecisionTransvectionLists
import Mathlib.Tactic

/-! Words in the P₁ alphabet (no transvection into the first column).
Work at top rank at least four, so the complementary block has three
coordinates for multiplication of free-algebra expressions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionPOneWords

open MatrixMachineWitness MatrixGroupGeneration MatrixGroupWords PrecisionGateLists
open PrecisionTransvectionLists MatrixSOSKazhdanInputs MatrixRationalSOSSearch
open FiniteMatrixSpecialization
open HaltingGroupWitness (Word value value_cons value_nil)
open FourRelatorCompiler (Generator)

def complement (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) : Fin 3 ↪ Fin ((n + 1) + 3) :=
  let i' := i.pred hi
  let j' := j.pred hj
  have h : i' ≠ j' := fun he => hij (by simpa [i', j'] using congrArg Fin.succ he)
  (triangle i' j' (PrecisionTransvectionLists.third i' j') h
    (third_ne_left h).symm (third_ne_right h).symm).trans (Fin.succEmb (n + 3))

private theorem complement_zero (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) : complement n hi hj hij 0 = i := Fin.succ_pred i hi

private theorem complement_one (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) : complement n hi hj hij 1 = j := Fin.succ_pred j hj

theorem complement_nonzero (n : ℕ) {i j : Fin ((n + 1) + 3)}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (k : Fin 3) :
    complement n hi hj hij k ≠ 0 := Fin.succ_ne_zero _

def localLetter (n : ℕ) {i j : Fin (n + 3)} (hij : i ≠ j) (hj : j ≠ 0)
    (s : Coefficient) : POneLetter n := ⟨(⟨(i, j), hij⟩, s), hj⟩

def complementWord (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (p : RelatorExpr Generator) : Word (POneLetter (n + 1)) :=
  let e := complement n hi hj hij
  expressionWord
    (fun a b h => localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij b) 0)
    (fun a b h g => localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij b)
      (variableIndex g)) p 0 1 (by decide)

private theorem complementWord_value (n : ℕ) {i j : Fin ((n + 1) + 3)}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (p : RelatorExpr Generator) :
    value (letter (n + 1) (pOneLabel (n + 1))) (complementWord n hi hj hij p) =
      transvectionUnit (top (n + 1) i) (top (n + 1) j)
        ((top (n + 1)).injective.ne hij) p.polynomial := by
  let e := complement n hi hj hij
  have hv := value_expressionWord (e.trans (top (n + 1)))
    (letter (n + 1) (pOneLabel (n + 1))) (FreeAlgebra.ι (ZMod 2))
    (fun a b h => localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij b) 0)
    (fun a b h g => localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij b)
      (variableIndex g))
  have h₀ (a b) (h : a ≠ b) :
      letter (n + 1) (pOneLabel (n + 1))
        (localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij b) 0) =
      transvectionUnit ((e.trans (top (n + 1))) a) ((e.trans (top (n + 1))) b)
        ((e.trans (top (n + 1))).injective.ne h) 1 := rfl
  have h₁ (a b) (h : a ≠ b) (g : Generator) :
      letter (n + 1) (pOneLabel (n + 1))
        (localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij b)
          (variableIndex g)) =
      transvectionUnit ((e.trans (top (n + 1))) a) ((e.trans (top (n + 1))) b)
        ((e.trans (top (n + 1))).injective.ne h) (FreeAlgebra.ι (ZMod 2) g) := by
    change transvectionUnit _ _ ((e.trans (top (n + 1))).injective.ne h)
      (coeff (FreeAlgebra.ι (ZMod 2)) (variableIndex g)) = _
    rw [coeff_var]
  exact (hv h₀ h₁ p 0 1 (by decide)).trans (by
    simp only [Function.Embedding.trans_apply, e, complement_zero, complement_one,
      RelatorExpr.polynomial])

/-- Construct any permitted elementary matrix using the P₁ alphabet. -/
def pOneWord (n : ℕ) {i j : Fin ((n + 1) + 3)} (hij : i ≠ j) (hj : j ≠ 0) (a : P) :
    Word (POneLetter (n + 1)) :=
  if hi : i = 0 then
    let k := PrecisionTransvectionLists.third i j
    let hik := (third_ne_left hij).symm
    let hkj := third_ne_right hij
    have hk : k ≠ 0 := fun h0 => third_ne_left hij (h0.trans hi.symm)
    wordComm [(localLetter (n + 1) hik hk 0, false)]
      (complementWord n hk hj hkj (polynomialExpr a))
  else complementWord n hi hj hij (polynomialExpr a)

theorem pOneWord_value (n : ℕ) {i j : Fin ((n + 1) + 3)} (hij : i ≠ j) (hj : j ≠ 0) (a : P) :
    value (letter (n + 1) (pOneLabel (n + 1))) (pOneWord n hij hj a) =
      transvectionUnit (top (n + 1) i) (top (n + 1) j) ((top (n + 1)).injective.ne hij)
        (algebraEquiv.symm (ExecutableFreePolynomial.value a)) := by
  unfold pOneWord
  split <;> rename_i hi
  · rw [value_wordComm, complementWord_value, value_cons, value_nil, ite_eq_right (by decide),
      mul_one]
    let k := PrecisionTransvectionLists.third i j
    let U := transvectionUnit (top (n + 1) i) (top (n + 1) k)
      ((top (n + 1)).injective.ne (third_ne_left hij).symm) (1 : A)
    change U * _ * U⁻¹ * _ = _
    unfold U k
    rw [transvection_comm, one_mul, polynomialExpr_exact]
  · rw [complementWord_value, polynomialExpr_exact]

end Papers.LowTotalDegree.BCSHalting.PrecisionPOneWords
