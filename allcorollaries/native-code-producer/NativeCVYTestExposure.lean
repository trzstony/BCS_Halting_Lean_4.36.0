import NativeCVYDrawTransport

/-! The ordinary native line names, affine parameters and hidden
probe data yield the original CVY test law under exact relabeling.
The designated binary branch remains anchored at parameter zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeCVYTestExposure

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeCVYProbeTransport HaltingLCS.NativeCVYInnerLineTransport
open HaltingLCS.NativeCVYDrawTransport HaltingLCS.NativeCanonicalLineLegal
open ProjectionPCPFieldBitNativeCodec
open CVY
open HaltingLCSKernelSampler (lineCoord)

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {e k m s : ℕ} (M : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = e)]

def nativeOuterPoint (locations : Fin k → Point (K M) m) (j : OuterQuestion (K M) k m)
    (t : K M) : Point (K M) m :=
  match j with
  | .inl l => CanonicalVerifierLines.point (label M) l t
  | .inr (i,v) => locations i + t • v

def nativeTest (locations : Fin k → Point (K M) m) : BitDraw (K M) k m s → BitTest (K M) k m s
  | .inl (j,l,u) => .inl (.inl (j,l), .inl (j, CanonicalVerifierLines.point (label M) l u), u)
  | .inr ((j,t,z),some u) => .inl (.inr (j,t,z), .inl (j,CVY.probePoint t z u.val), u.val)
  | .inr ((j,t,z),none) =>
    match j with
    | .inl l => .inl (.inr (.inl l,t,z), .inr (nativeOuterPoint M locations (.inl l) t), 0)
    | .inr (i,v) =>
      if t = 0 then .inr (.inr (.inr (i,v),t,z),i)
      else .inl (.inr (.inr (i,v),t,z), .inr (nativeOuterPoint M locations (.inr (i,v)) t), 0)

def reparamAlice (R : Reparam (K M) k m) : AliceQuestion (K M) k m s → AliceQuestion (K M) k m s
  | .inl (j,l) => .inl (j,lineEquiv (R.a j) (R.b j) (R.nonzero j) l)
  | .inr (j,t,z) => .inr (j,scalarEquiv (R.a j) (R.b j) (R.nonzero j) t,scale (R.a j) z)

def reparamBobField (R : Reparam (K M) k m) : BobFieldQuestion (K M) k m s → BobFieldQuestion (K M) k m s
  | .inl (j,y) => .inl (j,translate (R.a j) (R.b j) y)
  | .inr x => .inr x

def reparamTest (R : Reparam (K M) k m) : BitTest (K M) k m s → BitTest (K M) k m s
  | .inl (a,b,u) =>
    let v := match a with
      | .inl (j,l) => parameterEquiv M (R.a j) (R.b j) (R.nonzero j) l u
      | .inr _ => u
    .inl (reparamAlice M R a,reparamBobField M R b,v)
  | .inr (a,i) => .inr (reparamAlice M R a,i)

abbrev affineParam (j : OuterQuestion (K M) k m) : K M ≃ K M :=
  let R := actualReparam M (k := k) (m := m)
  scalarEquiv (R.a j) (R.b j) (R.nonzero j)

theorem ordinaryOuter_point (locations : Fin k → Point (K M) m)
    (l : LocalVerifierSampler.Line (K M) m) (t : K M) :
    nativeOuterPoint M locations (.inl l) (affineParam M (Sum.inl l : OuterQuestion (K M) k m) t) =
      outerPoint locations (.inl l) t := by
  let u := affineParam M (Sum.inl l : OuterQuestion (K M) k m) t
  have ht : lineCoord l (canonicalLinePoint M l u) = t := by
    rw [old_coordinate]
    change oldOffset M l + oldScale M l *
      ((oldScale M l)⁻¹*t + (-(oldOffset M l)/oldScale M l)) = t
    field_simp [oldScale_ne_zero M l]
    ring
  have h := congrArg (RecoveryLineExtension.parameterEquiv l) ht
  simp only [lineCoord, Equiv.apply_symm_apply] at h
  exact congrArg Subtype.val h

theorem pointedParam (i : Fin k) (v : Point (K M) m) (t : K M) :
    affineParam M (.inr (i,v)) t = t := by
  change (1 : K M)*t+0 = t
  rw [one_mul, add_zero]

theorem nativeTest_commutes (locations : Fin k → Point (K M) m) (d : BitDraw (K M) k m s) :
    nativeTest M locations (reparamDraw M (actualReparam M) d) =
      reparamTest M (actualReparam M) (testForDraw locations d) := by
  let R := actualReparam M (k := k) (m := m)
  rcases d with ⟨j,l,u⟩ | ⟨⟨j,t,z⟩,o⟩
  · have h := point_transport M (R.a j) (R.b j) (R.nonzero j) l u
    change CanonicalVerifierLines.point (label M) (lineEquiv (R.a j) (R.b j) (R.nonzero j) l)
      (parameterEquiv M (R.a j) (R.b j) (R.nonzero j) l u) =
      translate (R.a j) (R.b j) (LocalVerifierSampler.point l u) at h
    simp only [reparamDraw, nativeTest, testForDraw, reparamTest, reparamAlice, reparamBobField]
    rw [h]
  · cases o with
    | some u =>
      simp only [reparamDraw, nativeTest, testForDraw, reparamTest, reparamAlice, reparamBobField]
      rw [actual_probe_reparameterize]
      rfl
    | none =>
      rcases j with l | ⟨i,v⟩
      · simp only [reparamDraw, nativeTest, testForDraw, reparamTest, reparamAlice, reparamBobField]
        rw [ordinaryOuter_point]
      · simp only [reparamDraw, nativeTest, testForDraw]
        change (if affineParam M (.inr (i,v)) t = 0 then _ else _) =
          reparamTest M R (if t = 0 then _ else _)
        rw [pointedParam]
        by_cases ht : t = 0
        · simp only [ht, ite_true, reparamTest, reparamAlice]
          rw [pointedParam]
        · simp only [ht, ite_false, reparamTest, reparamAlice, reparamBobField]
          rw [pointedParam]
          rfl

theorem nativeTestLaw_transport (locations : Fin k → Point (K M) m)
    (outerWeight : PMF (OuterQuestion (K M) k m)) (hs : 0 < s) :
    (drawFrom outerWeight hs).map (nativeTest M locations) =
      ((drawFrom outerWeight hs).map (testForDraw locations)).map (reparamTest M (actualReparam M)) := by
  calc
    _ = ((drawFrom outerWeight hs).map (reparamDraw M (actualReparam M))).map (nativeTest M locations) :=
      congrArg (fun p => p.map (nativeTest M locations)) (drawFrom_transport M (actualReparam M) outerWeight hs).symm
    _ = _ := by
      rw [PMF.map_comp, PMF.map_comp]
      apply congrArg ((drawFrom outerWeight hs).map)
      funext d
      exact nativeTest_commutes M locations d

end

end HaltingLCS.NativeCVYTestExposure

#print axioms HaltingLCS.NativeCVYTestExposure.ordinaryOuter_point
#print axioms HaltingLCS.NativeCVYTestExposure.nativeTest_commutes
#print axioms HaltingLCS.NativeCVYTestExposure.nativeTestLaw_transport
