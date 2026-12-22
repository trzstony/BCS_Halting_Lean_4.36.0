import NativeKernelPaddedInterpolation
import Papers.LowTotalDegree.BCSHalting.CVYBitLifting

/-! Evaluate the pinned binary-degree lift of a line polynomial. Each
coefficient multiplies exactly the coordinates named by its exponent
bits; no multivariate coefficient table is formed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYBinaryLiftEvaluation

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting Tuple CVY
open ProjectionPCPFieldBitNativeCodec
open HaltingLCS.NativeConcreteKernel NativeKernelPaddedInterpolation
open scoped BigOperators

abbrev Input := FieldParams × (Words × Words)
def encInput : Input ↪ List Bool := encPair encFieldParams (encPair encWords encWords)

def frame (p : Input) : NativeKernelPaddedInterpolation.Input := (p.1,0,0,0,[],[])
theorem frame_polytime : ComputableInPolyTime frame encInput NativeKernelPaddedInterpolation.encInput :=
  (fst encFieldParams (encPair encWords encWords)).prod (const (0,0,0,[],[]))

abbrev Monomial := Input × ℕ
def encMonomial : Monomial ↪ List Bool := encPair encInput encUnary
abbrev Factor := Monomial × ℕ
def encFactor : Factor ↪ List Bool := encPair encMonomial encUnary

def factor (q : Factor) : Word :=
  if Nat.testBit q.1.2 q.2 then q.1.1.2.2.getD q.2 []
  else foldWords true (frame q.1.1) []

theorem factor_polytime : ComputableInPolyTime factor encFactor encBits := by
  let p := fst encMonomial encUnary
  let j := snd encMonomial encUnary
  let e := p.fst'
  have a := listGetDWithInput e.snd'.snd' j []
  have b := (foldWords_polytime true).comp ((frame_polytime.comp e).prod (const []))
  exact (unary_testBit' p.snd' j).ite a b

def factors (p : Monomial) : Words := (List.range p.1.2.2.length).map (fun j => factor (p,j))
theorem factors_polytime : ComputableInPolyTime factors encMonomial encWords := by
  let p := fst encInput encUnary
  exact mapWithInput (f := fun p j => factor (p,j))
    (unary_range' ((length_list encBits).comp p.snd'.snd')) factor_polytime

def term (p : Monomial) : Word :=
  nativeBinaryFieldMul (p.1.1.2,p.1.2.1.getD p.2 [],foldWords true (frame p.1) (factors p))

theorem term_polytime : ComputableInPolyTime term encMonomial encBits := by
  let p := fst encInput encUnary
  have a := listGetDWithInput p.snd'.fst' (snd encInput encUnary) []
  have b := (foldWords_polytime true).comp ((frame_polytime.comp p).prod factors_polytime)
  exact nativeBinaryFieldMul_polytime.comp (p.fst'.snd'.prod (a.prod b))

def terms (p : Input) : Words := (List.range p.2.1.length).map (fun i => term (p,i))
theorem terms_polytime : ComputableInPolyTime terms encInput encWords := by
  let e := snd encFieldParams (encPair encWords encWords)
  exact mapWithInput (f := fun p i => term (p,i)) (unary_range' ((length_list encBits).comp e.fst'))
    term_polytime

def liftWord (p : Input) : Word := foldWords false (frame p) (terms p)
theorem liftWord_polytime : ComputableInPolyTime liftWord encInput encBits :=
  (foldWords_polytime false).comp (frame_polytime.prod terms_polytime)

noncomputable section

local notation "Bit" => ZMod 2
variable {k s : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
local notation "Q" => K M
local notation "w" => wire M

def fromActual (p : Polynomial Q) (x : Fin s → Q) : Input :=
  ((k,residueBoolWord M),List.ofFn (fun i : Fin (2^s) => w (p.coeff i.val)),List.ofFn (w ∘ x))

private theorem getD_ofFn {A : Type} {d : ℕ} (f : Fin d → A) (i : Fin d) (a : A) :
    (List.ofFn f).getD i.val a = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

private theorem factor_exact (hk : 0 < k) (p : Polynomial Q) (x : Fin s → Q)
    (i : Fin (2^s)) (j : Fin s) :
    factor ((fromActual M p x,i.val),j.val) = w (x j ^ binaryExponents s i.val j) := by
  let q := fromActual M p x
  have qj : q.2.2.getD j.val [] = w (x j) := getD_ofFn _ j _
  change (if i.val.testBit j.val then q.2.2.getD j.val [] else foldWords true (frame q) []) =
    w (x j ^ binaryExponents s i.val j)
  rw [binaryExponents_apply]
  by_cases hj : i.val.testBit j.val = true
  · rw [ite_eq_left hj,ite_eq_left hj,pow_one]
    exact qj
  · rw [ite_eq_right hj,ite_eq_right hj,pow_zero]
    simpa only [List.map_nil,List.prod_nil] using foldWords_mul_exact M (frame q) rfl rfl hk []

private theorem term_exact (hk : 0 < k) (p : Polynomial Q) (x : Fin s → Q)
    (i : Fin (2^s)) :
    term (fromActual M p x,i.val) = w (p.coeff i.val * ∏ j, x j ^ binaryExponents s i.val j) := by
  let q := fromActual M p x
  let f (j : Fin s) := x j ^ binaryExponents s i.val j
  have he : factors (q,i.val) = (List.ofFn f).map w := by
    change (List.range (List.ofFn (w ∘ x)).length).map (fun j => factor ((q,i.val),j)) = _
    rw [List.length_ofFn,range_as_ofFn,List.map_ofFn]
    exact congrArg (fun g : Fin s → Word => List.ofFn g) (funext fun j => factor_exact M hk p x i j)
  have hi : q.2.1.getD i.val [] = w (p.coeff i.val) := getD_ofFn _ i _
  rw [term,hi,he,foldWords_mul_exact M (frame q) rfl rfl hk,List.prod_ofFn]
  exact wire_mul M (p.coeff i.val) (∏ j, f j)

theorem liftWord_exact (hk : 0 < k) (p : Polynomial Q) (x : Fin s → Q) :
    liftWord (fromActual M p x) = w (MvPolynomial.eval x (binaryLift s p)) := by
  let q := fromActual M p x
  let f (i : Fin (2^s)) := p.coeff i.val * ∏ j : Fin s, x j ^ binaryExponents s i.val j
  have hs : terms q = (List.ofFn f).map w := by
    change (List.range (List.ofFn (fun i : Fin (2^s) => w (p.coeff i.val))).length).map
      (fun i => term (q,i)) = _
    rw [List.length_ofFn,range_as_ofFn,List.map_ofFn]
    exact congrArg (fun g : Fin (2^s) → Word => List.ofFn g) (funext fun i => term_exact M hk p x i)
  rw [liftWord,hs,foldWords_add_exact M (frame q) rfl,List.sum_ofFn]
  apply congrArg w
  change (∑ i : Fin (2^s), p.coeff i.val * ∏ j : Fin s, x j ^ binaryExponents s i.val j) = _
  rw [binaryLift_apply,map_sum, ← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => MvPolynomial.eval x (MvPolynomial.monomial (binaryExponents s i) (p.coeff i))) (2^s)]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

end
end HaltingLCS.NativeCVYBinaryLiftEvaluation

#print axioms HaltingLCS.NativeCVYBinaryLiftEvaluation.liftWord_polytime
#print axioms HaltingLCS.NativeCVYBinaryLiftEvaluation.liftWord_exact
