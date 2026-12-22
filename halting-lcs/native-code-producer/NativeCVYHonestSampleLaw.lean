import NativeCVYHonestAnswers

/-! The native honest answers are the manuscript's polynomial answers
under the actual scalar order and affine point exposures. The lookup
equalities are kept explicit here so the occurrence decoder can supply
them directly without needing identical implementations of the sampler. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestAnswers

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (Outer)
open ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeAffine
open HaltingLCS.NativeConcreteKernel
open NativeKernelPaddedInterpolation (Word Words)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
local notation "Bit" => ZMod 2
variable {k m s : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
variable [CharP (K M) 2]
local notation "Q" => K M
local notation "w" => wire M
local notation "q" => (2^k)
local notation "coeffLimit" => (Fintype.card Q - 1)


private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

def scalar (i : Fin q) : Q := (label M).symm i

def ScalarFidelity (g : Geom) : Prop :=
  fieldParams g = (k,residueBoolWord M) ∧
    fieldWords g = List.ofFn (w ∘ scalar M)

theorem ScalarFidelity.size {g : Geom} (h : ScalarFidelity M g) :
    (fieldWords g).length = q := by simp [h.2]

theorem ScalarFidelity.at_eq {g : Geom} (h : ScalarFidelity M g) (i : Fin q) :
    scalarAt (g,i.val) = w (scalar M i) := by
  unfold scalarAt
  rw [h.2,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  rfl

/-- Relate the serialized outer samples at the prescribed key to the
restriction of the actual sparse grid polynomial. -/
theorem outerSamples_exact (st : State) (o : Outer) (p : Polynomial Q)
    (hf : ScalarFidelity M st.1.1)
    (hGrid : ∀ i : Fin q, NativeCVYHonestGrid.gridWord (st.1.2,st.2,outerPointWord ((st,o),i.val)) =
      w (p.eval (scalar M i))) :
    outerSamples (st,o) = NativeCVYSampledCoefficients.fromActual M p := by
  have hterm (i : Fin q) : outerSample ((st,o),i.val) =
      (w (scalar M i),w (p.eval (scalar M i))) := by
    change (scalarAt (st.1.1,i.val),NativeCVYHonestGrid.gridWord
      (st.1.2,st.2,outerPointWord ((st,o),i.val))) = _
    rw [ScalarFidelity.at_eq M hf i,hGrid i]
  change (fieldParams st.1.1,(List.range (fieldWords st.1.1).length).map
    (fun u => outerSample ((st,o),u))) = ((k,residueBoolWord M),
      List.ofFn (fun i : Fin q => (w (scalar M i),w (p.eval (scalar M i)))))
  rw [hf.1,ScalarFidelity.size M hf,range_as_ofFn]
  exact congrArg (fun xs : List NativeCVYSampledCoefficients.Sample =>
    (((k,residueBoolWord M),xs) : NativeCVYSampledCoefficients.Samples))
    (congrArg (fun f : Fin q → NativeCVYSampledCoefficients.Sample => List.ofFn f) (funext hterm))


theorem outerCoefficients_exact (st : State) (o : Outer) (p : Polynomial Q)
    (hk : 0 < k) (hf : ScalarFidelity M st.1.1) (hs : innerDim st.1.1 = s)
    (hc : 2^s ≤ coeffLimit) (hp : p.natDegree < coeffLimit)
    (hGrid : ∀ i : Fin q, NativeCVYHonestGrid.gridWord (st.1.2,st.2,outerPointWord ((st,o),i.val)) =
      w (p.eval (scalar M i))) :
    outerCoefficients (st,o) = List.ofFn (fun i : Fin (2^s) => w (p.coeff i.val)) := by
  have hcap : liftCount st.1.1 = 2^s := by
    rw [liftCount,ScalarFidelity.size M hf,hs,min_eq_right]
    have hc' : 2^s ≤ 2^k - 1 :=
      hc.trans_eq (congrArg (fun n : ℕ => n - 1) (nativeField_card M))
    exact hc'.trans (Nat.sub_le _ _)
  rw [outerCoefficients,outerSamples_exact M st o p hf hGrid,hcap]
  exact NativeCVYSampledCoefficients.allCoeffs_exact M hk p _ hc hp

/-- The inner sample array is the exact univariate restriction of the
pinned binary lift, at its canonical affine points. -/

theorem innerSamples_exact (g : Geom) (key : ℕ ⊕ (ℕ × ℕ)) (p : Polynomial Q)
    (x v : Fin s → Q) (hk : 0 < k) (hf : ScalarFidelity M g)
    (hPoint : ∀ i : Fin q, innerPointWord (((g,List.ofFn (fun j : Fin (2^s) => w (p.coeff j.val))),key),i.val) =
      List.ofFn (w ∘ (x + scalar M i • v))) :
    innerSamples ((g,List.ofFn (fun j : Fin (2^s) => w (p.coeff j.val))),key) =
      NativeCVYSampledCoefficients.fromActual M (restrictLine (binaryLift s p) x v) := by
  let r : InnerRequest := ((g,List.ofFn (fun j : Fin (2^s) => w (p.coeff j.val))),key)
  have hterm (i : Fin q) : innerSample (r,i.val) =
      (w (scalar M i),w ((restrictLine (binaryLift s p) x v).eval (scalar M i))) := by
    unfold innerSample
    change (scalarAt (g,i.val),NativeCVYBinaryLiftEvaluation.liftWord
      (fieldParams g,r.1.2,innerPointWord (r,i.val))) = _
    rw [ScalarFidelity.at_eq M hf i,hf.1,hPoint i]
    have he := NativeCVYBinaryLiftEvaluation.liftWord_exact M hk p (x + scalar M i • v)
    rw [eval_restrictLine]
    exact congrArg (fun b : Word => (w (scalar M i),b)) he
  change (fieldParams g,(List.range (fieldWords g).length).map
    (fun u => innerSample (r,u))) = ((k,residueBoolWord M),
      List.ofFn (fun i : Fin q => (w (scalar M i),w ((restrictLine (binaryLift s p) x v).eval (scalar M i)))))
  rw [hf.1,ScalarFidelity.size M hf,range_as_ofFn]
  exact congrArg (fun xs : List NativeCVYSampledCoefficients.Sample =>
    (((k,residueBoolWord M),xs) : NativeCVYSampledCoefficients.Samples))
    (congrArg (fun f : Fin q → NativeCVYSampledCoefficients.Sample => List.ofFn f) (funext hterm))

/-- Full degree-first, residue-bit-second answer word for the
same visible Alice key and actual forward line parametrization. -/
theorem aliceAnswer_exact (st : State) (key : AliceKey) (p : Polynomial Q)
    (x v : Fin s → Q) (hk : 0 < k) (hf : ScalarFidelity M st.1.1)
    (hs : innerDim st.1.1 = s) (hc : 2^s ≤ coeffLimit) (hp : p.natDegree < coeffLimit)
    (hd : s+1 ≤ coeffLimit)
    (hGrid : ∀ i : Fin q, NativeCVYHonestGrid.gridWord (st.1.2,st.2,
      outerPointWord ((st,key.1),i.val)) = w (p.eval (scalar M i)))
    (hPoint : ∀ i : Fin q,
      innerPointWord (((st.1.1,List.ofFn (fun j : Fin (2^s) => w (p.coeff j.val))),key.2),i.val) =
        List.ofFn (w ∘ (x + scalar M i • v))) :
    aliceAnswer (st,key) = (List.ofFn (fun j : Fin (s+1) =>
      w ((restrictLine (binaryLift s p) x v).coeff j.val))).flatten := by
  have hdeg := (natDegree_restrictLine_le (binaryLift s p) x v).trans
    (binaryLift_totalDegree_le s p)
  rw [aliceAnswer,aliceCoefficients,outerCoefficients_exact M st key.1 p hk hf hs hc hp hGrid,
    innerSamples_exact M st.1.1 key.2 p x v hk hf hPoint,hs,
    NativeCVYSampledCoefficients.allCoeffs_exact M hk _ _ hd (by omega)]

/-- Bob's inner answer uses the same visible outer key and polynomial,
and only his decoded ambient point as evaluation argument. -/
theorem innerBob_exact (st : State) (o : Outer) (j : ℕ) (p : Polynomial Q) (x : Fin s → Q)
    (hk : 0 < k) (hf : ScalarFidelity M st.1.1) (hs : innerDim st.1.1 = s)
    (hc : 2^s ≤ coeffLimit) (hp : p.natDegree < coeffLimit)
    (hGrid : ∀ i : Fin q, NativeCVYHonestGrid.gridWord (st.1.2,st.2,outerPointWord ((st,o),i.val)) =
      w (p.eval (scalar M i)))
    (hPoint : (innerSide st.1.1).2.getD j [] = List.ofFn (w ∘ x)) :
    innerBob (st,o,j) = w (MvPolynomial.eval x (binaryLift s p)) := by
  change NativeCVYBinaryLiftEvaluation.liftWord (fieldParams st.1.1,outerCoefficients (st,o),
    (innerSide st.1.1).2.getD j []) = _
  rw [outerCoefficients_exact M st o p hk hf hs hc hp hGrid,hf.1,hPoint]
  exact NativeCVYBinaryLiftEvaluation.liftWord_exact M hk p x


end
end HaltingLCS.NativeCVYHonestAnswers

#print axioms HaltingLCS.NativeCVYHonestAnswers.aliceAnswer_exact
#print axioms HaltingLCS.NativeCVYHonestAnswers.innerBob_exact
