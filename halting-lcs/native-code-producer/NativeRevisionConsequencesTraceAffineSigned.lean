import NativeRevisionConsequencesTraceParity
import Papers.LowTotalDegree.BCSHalting.BaseAffineProjectors
import Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryCompleteness

/-! The old joint measurements are not themselves signed permutations;
their character observations are. These lemmas expose the actual
products of selected free variables and single variable reflections. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000
namespace HaltingLCS.NativeRevisionConsequencesTraceAffineSigned
open Classical Matrix
open Papers.LowTotalDegree.BCSHalting
open BaseAffineData BaseGame QuantumParallelRepetition
open ProjectiveLegalRows HaltingLCSBinaryComparison VerifierPerfectBits
open NativeRevisionConsequencesTraceSignedPermutation NativeRevisionConsequencesTraceParity
noncomputable section

theorem bitPhase_add' (a b : ZMod 2) :
    bitPhase (a+b) = bitPhase a * bitPhase b := by
  rcases zmod_cases a with rfl | rfl <;> rcases zmod_cases b with rfl | rfl <;>
    simp [bitPhase,show (1 : ZMod 2) + 1 = 0 by decide]

theorem bitPhase_sum {I : Type} (s : Finset I) (v : I → ZMod 2) :
    bitPhase (∑ i ∈ s,v i) = ∏ i ∈ s,bitPhase (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [bitPhase]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,bitPhase_add',ih]

theorem bitPhase_ofBool (b : Bool) : bitPhase (ofBool b) =
    NativeRevisionConsequencesTraceSignedPermutation.sign b := by
  cases b <;> simp [bitPhase,ofBool,NativeRevisionConsequencesTraceSignedPermutation.sign]

theorem bitPhase_mask {I : Type} [Fintype I] (h a : I → ZMod 2) :
    bitPhase (h ⬝ᵥ a) =
      ∏ i ∈ (Finset.univ.filter fun i => h i ≠ 0),
        NativeRevisionConsequencesTraceSignedPermutation.sign (zbit (a i)) := by
  rw [dotProduct,bitPhase_sum,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  rcases zmod_cases (h i) with hz | ho
  · simp [hz,bitPhase]
  · rw [ho,one_mul,← ofBool_zbit (a i),bitPhase_ofBool]
    simp

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X] {m : ℕ}
variable {D : Layout X V}

private theorem affine_left_eigen (S : OperatorSolution D m) (x : X)
    (a : Fin ((data D).width x) → ZMod 2) (j : Fin ((data D).width x)) :
    S.reflection (var D x j).val * ((affineProjectors S).left x).effect a =
      NativeRevisionConsequencesTraceSignedPermutation.sign (zbit (a j)) •
        ((affineProjectors S).left x).effect a := by
  simp only [affineProjectors,OutcomeRelabel.pushPOVM]
  rw [Matrix.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hj := (Finset.mem_erase.mp (var D x j).property).2
  rw [S.row_eigen_active x hj]
  have he : ofBool (u (var D x j).val) = a j :=
    congrFun (Finset.mem_filter.mp hu).2 j
  have hb : u (var D x j).val = zbit (a j) := by
    simpa using congrArg zbit he
  rw [hb]
  cases zbit (a j) <;> simp [BaseSpectral.sign,NativeRevisionConsequencesTraceSignedPermutation.sign]

/-- Any mask of the free base-row answer is exactly a product of the
selected row reflections and therefore signed. -/
theorem base_left_signed (S : OperatorSolution D m)
    (hS : ∀ v, SignedPermutation (S.reflection v)) (x : X)
    (h : Fin ((data D).width x) → ZMod 2) :
    SignedPermutation (observe ((affineProjectors S).left x)
      (fun a => bitPhase (h ⬝ᵥ a))) := by
  let I := Fin ((data D).width x)
  let l : List I := (Finset.univ.filter fun i : I => h i ≠ 0).toList
  let b (a : I → ZMod 2) (i : I) := zbit (a i)
  let U (i : I) := S.reflection (var D x i).val
  let E := ((affineProjectors S).left x).effect
  have he (a : I → ZMod 2) : character l b a = bitPhase (h ⬝ᵥ a) := by
    rw [bitPhase_mask]
    unfold character l b
    rw [Finset.prod_map_toList]
  unfold observe
  rw [show (fun a => bitPhase (h ⬝ᵥ a) • E a) =
      (fun a => character l b a • E a) from funext fun a => by rw [he]]
  exact parity_signed l U E b (by
      convert ((affineProjectors S).left x).complete using 1 <;> ext i j <;> simp [Matrix.one_apply])
    (affine_left_eigen S x) (fun i => hS _)

private theorem affine_right_eigen (S : OperatorSolution D m) (y : V)
    (a : Fin 1 → ZMod 2) :
    S.reflection y * ((affineProjectors S).right y).effect a =
      NativeRevisionConsequencesTraceSignedPermutation.sign (zbit (a 0)) •
        ((affineProjectors S).right y).effect a := by
  simp only [affineProjectors,OutcomeRelabel.pushPOVM]
  rw [Matrix.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  change S.reflection y * BaseSpectral.bitEffect (S.reflection y) b = _
  rw [BaseSpectral.bitEffect_eigen _ (S.involutive y)]
  have h : ofBool b = a 0 := congrFun (Finset.mem_filter.mp hb).2 0
  have hb' : b = zbit (a 0) := by simpa using congrArg zbit h
  rw [hb']
  cases zbit (a 0) <;> simp [BaseGame.OperatorSolution.variablePOVM,BaseSpectral.bitPOVM,BaseSpectral.sign,NativeRevisionConsequencesTraceSignedPermutation.sign]

theorem base_right_signed (S : OperatorSolution D m)
    (hS : ∀ v, SignedPermutation (S.reflection v)) (y : V)
    (h : Fin 1 → ZMod 2) :
    SignedPermutation (observe ((affineProjectors S).right y)
      (fun a => bitPhase (h ⬝ᵥ a))) := by
  let l : List (Fin 1) := (Finset.univ.filter fun i : Fin 1 => h i ≠ 0).toList
  let b (a : Fin 1 → ZMod 2) (i : Fin 1) := zbit (a i)
  let U (_ : Fin 1) := S.reflection y
  let E := ((affineProjectors S).right y).effect
  have he (a : Fin 1 → ZMod 2) : character l b a = bitPhase (h ⬝ᵥ a) := by
    rw [bitPhase_mask]
    unfold character l b
    rw [Finset.prod_map_toList]
  unfold observe
  rw [show (fun a => bitPhase (h ⬝ᵥ a) • E a) =
      (fun a => character l b a • E a) from funext fun a => by rw [he]]
  refine parity_signed l U E b (by
    convert ((affineProjectors S).right y).complete using 1 <;> ext i j <;> simp [Matrix.one_apply]) ?_ (fun i => hS _)
  intro a i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact affine_right_eigen S y a
end
end HaltingLCS.NativeRevisionConsequencesTraceAffineSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceAffineSigned.base_left_signed
#print axioms HaltingLCS.NativeRevisionConsequencesTraceAffineSigned.base_right_signed
