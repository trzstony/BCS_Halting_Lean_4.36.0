import NativeCVYInnerLineTransport
import NativeCanonicalLineLegal

/-! The complete private CVY draw law is invariant under the canonical
orientation changes, also for arbitrary supplied outer weights. This
is an equality of distributions before hiding the probe parameter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeCVYDrawTransport

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeCVYProbeTransport HaltingLCS.NativeCVYInnerLineTransport
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCanonicalLineLegal
open ProjectionPCPFieldBitNativeCodec
open CVY

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

def optionLaw (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    PMF (Option (NonzeroParameter F)) :=
  (bitUniform Bool).bind fun b =>
    if b then (bitUniform (NonzeroParameter F)).map some else PMF.pure none

def probeBranch (j : OuterQuestion F k m) : PMF (F × Point F s × Option (NonzeroParameter F)) :=
  (probeParameterLaw j).bind fun t => (bitUniform (Point F s)).bind fun z =>
    (optionLaw F).map fun u => (t,z,u)

theorem probeBranch_transport {a b : F} (j : OuterQuestion F k m) (ha : a ≠ 0)
    (hp : (probeParameterLaw j).map (scalarEquiv a b ha) = probeParameterLaw j) :
    (probeBranch (s := s) j).map (fun r =>
      (scalarEquiv a b ha r.1, scale a r.2.1, r.2.2)) = probeBranch j := by
  simp only [probeBranch, PMF.map_bind, PMF.map_comp, Function.comp_def]
  let inner (t : F) : PMF (F × Point F s × Option (NonzeroParameter F)) :=
    (bitUniform (Point F s)).bind fun z => (optionLaw F).map fun u => (t,z,u)
  have hi (t : F) : (bitUniform (Point F s)).bind (fun z => (optionLaw F).map fun u =>
      (scalarEquiv a b ha t, scale a z, u)) = inner (scalarEquiv a b ha t) := by
    change (bitUniform (Point F s)).bind ((fun z => (optionLaw F).map fun u =>
        (scalarEquiv a b ha t,z,u)) ∘ scaleEquiv a ha) = _
    rw [← PMF.bind_map, bitUniform_map_equiv]
  simp_rw [hi]
  change (probeParameterLaw j).bind (inner ∘ scalarEquiv a b ha) =
    (probeParameterLaw j).bind inner
  rw [← PMF.bind_map, hp]

def drawFrom (q : PMF (OuterQuestion F k m)) (hs : 0 < s) : PMF (BitDraw F k m s) :=
  q.bind fun j => (bitUniform Bool).bind fun localTest =>
    if localTest then
      (ordinaryPairLaw hs).map fun r => Sum.inl (j,r.1,r.2)
    else (probeBranch j).map fun r => Sum.inr ((j,r.1,r.2.1),r.2.2)

theorem drawFrom_original (hk : 0 < k) (hm : 0 < m) (hs : 0 < s) :
    drawFrom (F := F) (outerLaw hk hm) hs = bitDrawLaw hk hm hs := by
  unfold drawFrom bitDrawLaw
  let _ := LocalVerifierSampler.line_nonempty (F := F) hs
  apply congrArg ((outerLaw hk hm).bind)
  funext j
  apply congrArg ((bitUniform Bool).bind)
  funext b
  cases b
  · simp only [Bool.false_eq_true, ite_false, probeBranch, PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply congrArg ((probeParameterLaw j).bind)
    funext t
    apply congrArg ((bitUniform (Point F s)).bind)
    funext z
    rw [optionLaw, PMF.map_bind]
    apply congrArg ((bitUniform Bool).bind)
    funext c
    cases c
    · simp only [Bool.false_eq_true, ite_false, PMF.pure_map]
    · simp only [ite_true, PMF.map_comp]
      rfl
  · simp only [ite_true, ordinaryPairLaw, PMF.map_bind, PMF.map_comp]
    rfl

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {e : ℕ} (M : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = e)]

instance nativeCharP : CharP (K M) 2 :=
  charP_of_injective_algebraMap (algebraMap Bit (K M)).injective 2

structure Reparam (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m : ℕ) where
  a : OuterQuestion F k m → F
  b : OuterQuestion F k m → F
  nonzero : ∀ j, a j ≠ 0
  pointed_zero : ∀ i v, b (.inr (i,v)) = 0

def actualReparam : Reparam (K M) k m where
  a
  | .inl l => (oldScale M l)⁻¹
  | .inr _ => 1
  b
  | .inl l => -(oldOffset M l) / oldScale M l
  | .inr _ => 0
  nonzero
  | .inl l => inv_ne_zero (oldScale_ne_zero M l)
  | .inr _ => one_ne_zero
  pointed_zero _ _ := rfl

theorem anyParamLaw (R : Reparam (K M) k m) (j : OuterQuestion (K M) k m) :
    (probeParameterLaw j).map (scalarEquiv (R.a j) (R.b j) (R.nonzero j)) = probeParameterLaw j := by
  rcases j with l | ⟨i,v⟩
  · exact ordinary_parameter_transport l _ _ _
  · have he : (scalarEquiv (R.a (.inr (i,v))) (R.b (.inr (i,v))) (R.nonzero (.inr (i,v)))) =
      scalarEquiv (R.a (.inr (i,v))) 0 (R.nonzero (.inr (i,v))) := by
      rw [R.pointed_zero]
    rw [he]
    exact pointed_parameter_transport i v _ _

def reparamDraw (R : Reparam (K M) k m) : BitDraw (K M) k m s → BitDraw (K M) k m s
  | .inl (j,l,u) => .inl (j,lineEquiv (R.a j) (R.b j) (R.nonzero j) l,
      parameterEquiv M (R.a j) (R.b j) (R.nonzero j) l u)
  | .inr ((j,t,z),u) => .inr ((j,scalarEquiv (R.a j) (R.b j) (R.nonzero j) t,scale (R.a j) z),u)

theorem drawFrom_transport (R : Reparam (K M) k m) (q : PMF (OuterQuestion (K M) k m))
    (hs : 0 < s) : (drawFrom q hs).map (reparamDraw M R) = drawFrom q hs := by
  unfold drawFrom
  rw [PMF.map_bind]
  apply congrArg (q.bind)
  funext j
  rw [PMF.map_bind]
  apply congrArg ((bitUniform Bool).bind)
  funext c
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    have he : ((probeBranch (s := s) j).map (fun r : K M × Point (K M) s × Option (NonzeroParameter (K M)) =>
          (Sum.inr ((j,r.1,r.2.1),r.2.2) : BitDraw (K M) k m s))).map (reparamDraw M R) =
        ((probeBranch j).map (fun r => (scalarEquiv (R.a j) (R.b j) (R.nonzero j) r.1,
          scale (R.a j) r.2.1,r.2.2))).map (fun r => (Sum.inr ((j,r.1,r.2.1),r.2.2) : BitDraw (K M) k m s)) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [he, probeBranch_transport j (R.nonzero j) (anyParamLaw M R j)]
  · simp only [ite_true]
    have he : ((ordinaryPairLaw (F := K M) hs).map (fun r : LocalVerifierSampler.Line (K M) s × K M =>
          (Sum.inl (j,r.1,r.2) : BitDraw (K M) k m s))).map (reparamDraw M R) =
        ((ordinaryPairLaw hs).map (fun r => (lineEquiv (R.a j) (R.b j) (R.nonzero j) r.1,
          parameterEquiv M (R.a j) (R.b j) (R.nonzero j) r.1 r.2))).map (fun r =>
            (Sum.inl (j,r.1,r.2) : BitDraw (K M) k m s)) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [he, ordinaryInnerLaw_transport M hs (R.a j) (R.b j) (R.nonzero j)]

theorem actualDrawLaw_transport (hk : 0 < k) (hm : 0 < m) (hs : 0 < s) :
    (bitDrawLaw (F := K M) hk hm hs).map (reparamDraw M (actualReparam M)) = bitDrawLaw hk hm hs := by
  rw [← drawFrom_original hk hm hs]
  exact drawFrom_transport M (actualReparam M) _ hs

end

end HaltingLCS.NativeCVYDrawTransport

#print axioms HaltingLCS.NativeCVYDrawTransport.drawFrom_original
#print axioms HaltingLCS.NativeCVYDrawTransport.drawFrom_transport
#print axioms HaltingLCS.NativeCVYDrawTransport.actualDrawLaw_transport
