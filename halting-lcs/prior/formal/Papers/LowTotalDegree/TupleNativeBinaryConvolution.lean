module

public import Papers.LowTotalDegree.TupleNativeBinaryAddition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic

/-! Literal native carryless dense convolution with the counted prover's
little-endian order and padded coefficient count. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM Finset

local notation "Operands" => (List Bool × List Bool)
local notation "CoeffInput" => (Operands × ℕ)
local notation "encWords" => encPair encBits encBits
local notation "encCoeff" => encPair encWords encUnary

/-- Scan exactly the antidiagonal `(i,k-i)`, with zero padding when either
coefficient is absent. The index is unary in the machine certificate. -/
def nativeConvolutionTerms (p : CoeffInput) : List Bool :=
  (List.range (p.2 + 1)).map fun i => p.1.1.getD i false && p.1.2.getD (p.2 - i) false

def nativeConvolutionBit (p : CoeffInput) : Bool :=
  (nativeConvolutionTerms p).foldl Bool.xor false

/-- The counted convolution's complete padding, including the last high zero. -/
def nativeBinaryConvolution (p : Operands) : List Bool :=
  (List.range (p.1.length + p.1.length + 1)).map fun i => nativeConvolutionBit (p,i)

theorem nativeConvolutionTerms_polytime :
    ComputableInPolyTime nativeConvolutionTerms encCoeff encBits := by
  unfold nativeConvolutionTerms
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · fun_prop

theorem nativeConvolutionBit_polytime :
    ComputableInPolyTime nativeConvolutionBit encCoeff encBool :=
  ComputableInPolyTime.bitsFoldlWithInput Bool.xor
    nativeConvolutionTerms_polytime (.const false)

theorem nativeBinaryConvolution_polytime :
    ComputableInPolyTime nativeBinaryConvolution encWords encBits := by
  unfold nativeBinaryConvolution
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · exact nativeConvolutionBit_polytime

def nativeFieldBit (a : ZMod 2) : Bool := decide (a = 1)

theorem nativeFieldBit_add (a b : ZMod 2) :
    nativeFieldBit (a + b) = Bool.xor (nativeFieldBit a) (nativeFieldBit b) :=
  (show ∀ (a b : ZMod 2), nativeFieldBit (a + b) = Bool.xor (nativeFieldBit a) (nativeFieldBit b)
    by decide) a b

theorem nativeFieldBit_mul (a b : ZMod 2) :
    nativeFieldBit (a * b) = (nativeFieldBit a && nativeFieldBit b) :=
  (show ∀ (a b : ZMod 2), nativeFieldBit (a * b) = (nativeFieldBit a && nativeFieldBit b) by decide)
    a b

private theorem nativeFieldBit_sum (l : List (ZMod 2)) (a : ZMod 2) :
    (l.map nativeFieldBit).foldl Bool.xor (nativeFieldBit a) = nativeFieldBit (a + l.sum) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.foldl_cons, ← nativeFieldBit_add, ih, List.sum_cons, add_assoc]

theorem residueBoolWord_getD {e : ℕ} (v : Vector (ZMod 2) e) (i : ℕ) :
    (residueBoolWord v).getD i false = nativeFieldBit (residueCoeff v i) := by
  by_cases hi : i < e
  · have hp : i < (residueBoolWord v).length := by simpa [residueBoolWord] using hi
    unfold List.getD
    rw [List.getElem?_eq_getElem hp]
    simp only [Option.getD_some, residueBoolWord, List.getElem_ofFn, residueCoeff, dite_eq_left hi]
    rfl
  · have hp : (residueBoolWord v).length ≤ i := by
      simpa [residueBoolWord] using Nat.le_of_not_gt hi
    unfold List.getD
    simp [List.getElem?_eq_none hp, residueCoeff, hi, nativeFieldBit]

private theorem sum_map_range {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

/-- Figure-by-figure equivalence with the exact antidiagonal sum used by
the verifier; multiplication in each summand is a Boolean AND. -/
theorem nativeConvolutionBit_exact {e : ℕ} (a b : Vector (ZMod 2) e) (i : Fin (2 * e + 1)) :
    nativeConvolutionBit ((residueBoolWord a,residueBoolWord b),i.val) =
      nativeFieldBit ((residueConvolution a b).get i) := by
  unfold nativeConvolutionBit nativeConvolutionTerms
  simp only [residueBoolWord_getD, ← nativeFieldBit_mul]
  rw [show (false : Bool) = nativeFieldBit (0 : ZMod 2) by decide]
  let f (j : ℕ) := residueCoeff a j * residueCoeff b (i.val - j)
  change ((List.range (i.val + 1)).map (nativeFieldBit ∘ f)).foldl Bool.xor
    (nativeFieldBit 0) = _
  rw [← List.map_map, nativeFieldBit_sum, zero_add, sum_map_range]
  dsimp only [f]
  simp only [residueConvolution]
  have hi : ((Vector.ofFn (fun j : Fin (2 * e + 1) =>
        ∑ uv ∈ Finset.antidiagonal j.val, residueCoeff a uv.1 * residueCoeff b uv.2)).get i) =
        ∑ uv ∈ Finset.antidiagonal i.val, residueCoeff a uv.1 * residueCoeff b uv.2 :=
    Vector.getElem_ofFn i.isLt
  rw [hi]
  exact congrArg nativeFieldBit
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => residueCoeff a j * residueCoeff b k) i.val).symm

/-- Native executable output equals the original padded coefficient vector. -/
theorem nativeBinaryConvolution_exact {e : ℕ} (a b : Vector (ZMod 2) e) :
    nativeBinaryConvolution (residueBoolWord a,residueBoolWord b) =
      residueBoolWord (residueConvolution a b) := by
  apply List.ext_getElem (by simp [nativeBinaryConvolution, residueBoolWord]; omega)
  intro j hj hj'
  have hi : j < 2 * e + 1 := by simpa [residueBoolWord] using hj'
  simp only [nativeBinaryConvolution, List.getElem_map, List.getElem_range, residueBoolWord,
    List.getElem_ofFn]
  exact nativeConvolutionBit_exact a b ⟨j,hi⟩

/-- Keep the verifier's counted algorithm and its exact output unchanged. -/
theorem nativeBinaryConvolution_counted {e : ℕ} (a b : Vector (ZMod 2) e) :
    nativeBinaryConvolution (residueBoolWord a,residueBoolWord b) =
      residueBoolWord (chargedResidueConvolution a b).1 :=
  nativeBinaryConvolution_exact a b

end Papers.LowTotalDegree.Tuple
