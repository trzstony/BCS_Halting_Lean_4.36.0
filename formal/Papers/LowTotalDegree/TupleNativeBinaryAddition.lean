module

public import Papers.LowTotalDegree.TupleBinaryOperationCost
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import Mathlib.Tactic

/-! A native-machine certificate for one of the counted field primitives:
uniform characteristic-two addition with no input width hardcoded. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- The native machine reads the actual little-endian coefficient bits. -/
def residueBoolWord {n : ℕ} (a : Vector (ZMod 2) n) : List Bool :=
  List.ofFn (fun i => decide (a.get i = 1))

/-- One uniform machine handles all operand widths. Mismatched widths are
excluded by the external typed field codec. -/
def nativeResidueAddition (p : List Bool × List Bool) : List Bool :=
  p.1.zipWith Bool.xor p.2

/-- A width-independent one-state transducer. It emits no output
once either operand is exhausted, matching `List.zipWith` on all inputs. -/
def xorResidueTransducer : ZipTransducer Unit where
  q₀ := ()
  step _ p := ((), match p with
    | (some a, some b) => [Bool.xor a b]
    | _ => [])
  final _ := []
  length_step_le _ p := by obtain ⟨a,b⟩ := p; cases a <;> cases b <;> simp
  length_final_le _ := by decide

theorem xorResidueTransducer_run (a b : List Bool) :
    xorResidueTransducer.run () a b = nativeResidueAddition (a,b) := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil =>
      rw [ZipTransducer.run_nil_nil]
      rfl
    | cons b bs hb =>
      rw [ZipTransducer.run_nil_cons]
      change xorResidueTransducer.run () [] bs = nativeResidueAddition ([], b :: bs)
      exact hb
  | cons a as ha =>
    cases b with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      change xorResidueTransducer.run () as [] = nativeResidueAddition (a :: as, [])
      simpa [nativeResidueAddition] using ha []
    | cons b bs =>
      rw [ZipTransducer.run_cons_cons]
      change (a ^^ b) :: xorResidueTransducer.run () as bs =
        (a ^^ b) :: nativeResidueAddition (as, bs)
      rw [ha]

/-- The same concrete multitape transducer handles every coefficient
width with a linear step bound and linear work space. -/
theorem nativeResidueAddition_machine :
    ComputableInTimeAndSpace nativeResidueAddition (encPair encBits encBits) encBits
      (fun p => 3 * (encPair encBits encBits p).length + 1) (fun p => p.1.length + 2) :=
  xorResidueTransducer.computableInTimeAndSpace (fun p =>
    (xorResidueTransducer_run p.1 p.2).symm)

/-- On width-e operands the native step bound is `9e+4`. -/
theorem nativeResidueAddition_step_bound {e : ℕ} (a b : Vector (ZMod 2) e) :
    3 * (encPair encBits encBits (residueBoolWord a,residueBoolWord b)).length + 1 =
      9 * e + 4 := by
  simp only [length_encPair, residueBoolWord, encBits_apply, List.length_ofFn]
  omega

private theorem zmod_two_add_is_xor (a b : ZMod 2) :
    decide (a + b = 1) = Bool.xor (decide (a = 1)) (decide (b = 1)) :=
  (show ∀ (a b : ZMod 2), decide (a + b = 1) = Bool.xor (decide (a = 1)) (decide (b = 1))
    by decide) a b

/-- The uniform native operation has the exact residue-adder semantics. -/
theorem nativeResidueAddition_exact {n : ℕ} (a b : Vector (ZMod 2) n) :
    nativeResidueAddition (residueBoolWord a, residueBoolWord b) =
      residueBoolWord (residueAdd a b) := by
  apply List.ext_getElem (by simp [nativeResidueAddition, residueBoolWord])
  intro j hj hj'
  have hj₀ : j < n := by simpa [residueBoolWord] using hj'
  have hh : (Vector.ofFn fun i => a.get i + b.get i).get ⟨j,hj₀⟩ =
      a.get ⟨j,hj₀⟩ + b.get ⟨j,hj₀⟩ := Vector.getElem_ofFn hj₀
  simp only [nativeResidueAddition, residueBoolWord, List.getElem_zipWith, List.getElem_ofFn]
  exact (zmod_two_add_is_xor _ _).symm.trans (congrArg (fun x : ZMod 2 => decide (x = 1)) hh.symm)

/-- The counted `add` primitive has the same output as the native machine;
its recorded charge is one operation per coefficient. -/
theorem nativeResidueAddition_counted {e : ℕ} (modulus : Vector (ZMod 2) (e + 1))
    (a b : Vector (ZMod 2) e) :
    let r := chargedFieldExpr modulus (.add (.input a) (.input b))
    (residueBoolWord r.1, r.2) =
      (nativeResidueAddition (residueBoolWord a, residueBoolWord b), e) := by
  change (residueBoolWord (residueAdd a b), 0 + 0 + e) = _
  simp only [nativeResidueAddition_exact, zero_add]

/-- In characteristic two the same native machine implements the counted
`sub` primitive, which charges twice the coefficient width. -/
theorem nativeResidueSubtraction_counted {e : ℕ} (modulus : Vector (ZMod 2) (e + 1))
    (a b : Vector (ZMod 2) e) :
    let r := chargedFieldExpr modulus (.sub (.input a) (.input b))
    (residueBoolWord r.1, r.2) =
      (nativeResidueAddition (residueBoolWord a, residueBoolWord b), 2 * e) := by
  have hneg : residueNeg b = b := by
    apply Vector.ext
    intro j hj
    simp [residueNeg, ZMod.neg_eq_self_mod_two]
    rfl
  change (residueBoolWord (residueSub a b), 0 + 0 + 2 * e) = _
  simp only [residueSub, hneg, nativeResidueAddition_exact, zero_add]

end Papers.LowTotalDegree.Tuple
