import NativeCVYProbeTransport
import NativeConcreteViewLabels

/-! Exact transport of the actual CVY ordinary inner line and hidden
line parameter to the first/second-point numerical parametrization.
Both the line label and the sampled point are retained. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.NativeCVYInnerLineTransport

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeCVYProbeTransport
open ProjectionPCPFieldBitNativeCodec
open CVY

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

def translateEquiv (a b : F) (ha : a ≠ 0) : Point F s ≃ Point F s :=
  (scaleEquiv a ha).trans (Equiv.addRight (fun i : Fin s => b^(2^i.val)))

theorem translateEquiv_value (a b : F) (ha : a ≠ 0) (x : Point F s) :
    translateEquiv a b ha x = translate a b x := rfl

theorem scale_ne_zero (a : F) (ha : a ≠ 0) {v : Point F s} (hv : v ≠ 0) :
    scale a v ≠ 0 := by
  intro he
  have hz : scale a (0 : Point F s) = 0 := by
    funext i
    simp [scale]
  exact hv ((scaleEquiv a ha).injective (he.trans hz.symm))

def mapLine (a b : F) (ha : a ≠ 0) (l : LocalVerifierSampler.Line F s) :
    LocalVerifierSampler.Line F s :=
  ⟨l.val.map (translateEquiv a b ha).toEmbedding, by
    refine EndToEnd.mem_lines.mpr ⟨translate a b (LocalVerifierSampler.base l),
      scale a (LocalVerifierSampler.direction l),
      scale_ne_zero a ha (LocalVerifierSampler.direction_ne_zero l), ?_⟩
    ext y
    constructor
    · intro h
      obtain ⟨u,rfl⟩ := EndToEnd.mem_line.mp h
      exact Finset.mem_map.mpr ⟨LocalVerifierSampler.point l u, LocalVerifierSampler.point_mem l u,
        translate_line a b u (LocalVerifierSampler.base l) (LocalVerifierSampler.direction l)⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      rw [← LocalVerifierSampler.line_eq l] at hx
      obtain ⟨u,rfl⟩ := EndToEnd.mem_line.mp hx
      exact EndToEnd.mem_line.mpr ⟨u,
        (translate_line a b u (LocalVerifierSampler.base l) (LocalVerifierSampler.direction l)).symm⟩⟩

def lineEquiv (a b : F) (ha : a ≠ 0) :
    LocalVerifierSampler.Line F s ≃ LocalVerifierSampler.Line F s :=
  Equiv.ofBijective (mapLine a b ha) ((Finite.injective_iff_bijective).mp (by
    intro l r h
    apply Subtype.ext
    exact Finset.map_injective (translateEquiv a b ha).toEmbedding (congrArg Subtype.val h)))

def pointEquiv (a b : F) (ha : a ≠ 0) (l : LocalVerifierSampler.Line F s) :
    l.val ≃ (lineEquiv a b ha l).val :=
  (translateEquiv a b ha).subtypeEquiv (fun x => by
    change x ∈ l.val ↔ translateEquiv a b ha x ∈ l.val.map (translateEquiv a b ha).toEmbedding
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply])

def ordinaryPairLaw (hs : 0 < s) : PMF (LocalVerifierSampler.Line F s × F) :=
  letI := LocalVerifierSampler.line_nonempty (F := F) hs
  (bitUniform (LocalVerifierSampler.Line F s)).bind fun l =>
    (bitUniform F).map fun u => (l,u)

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def parameterEquiv (a b : K M) (ha : a ≠ 0) (l : LocalVerifierSampler.Line (K M) s) :
    K M ≃ K M :=
  ((bitLineParameterEquiv l).trans (pointEquiv a b ha l)).trans
    (canonicalLinePoint M (lineEquiv a b ha l)).symm

/-- The actual Bob field point transforms with the visible line label,
and the hidden coefficient-evaluation parameter is determined by that
point on the transformed canonical line. -/
theorem point_transport (a b : K M) (ha : a ≠ 0)
    (l : LocalVerifierSampler.Line (K M) s) (u : K M) :
    (canonicalLinePoint M (lineEquiv a b ha l) (parameterEquiv M a b ha l u)).val =
      translate a b (LocalVerifierSampler.point l u) := by
  change (canonicalLinePoint M (lineEquiv a b ha l)
    ((canonicalLinePoint M (lineEquiv a b ha l)).symm
      (pointEquiv a b ha l (bitLineParameterEquiv l u)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem ordinaryInnerLaw_transport (hs : 0 < s) (a b : K M) (ha : a ≠ 0) :
    (ordinaryPairLaw (F := K M) hs).map (fun r =>
      (lineEquiv a b ha r.1, parameterEquiv M a b ha r.1 r.2)) = ordinaryPairLaw hs := by
  unfold ordinaryPairLaw
  let _ := LocalVerifierSampler.line_nonempty (F := K M) hs
  rw [PMF.map_bind]
  have hl (l : LocalVerifierSampler.Line (K M) s) :
      ((bitUniform (K M)).map (fun u => (l,u))).map (fun r =>
        (lineEquiv a b ha r.1, parameterEquiv M a b ha r.1 r.2)) =
      (bitUniform (K M)).map (fun u => (lineEquiv a b ha l,u)) := by
    rw [PMF.map_comp]
    change (bitUniform (K M)).map ((fun u => (lineEquiv a b ha l,u)) ∘ parameterEquiv M a b ha l) = _
    rw [← PMF.map_comp, bitUniform_map_equiv]
  simp_rw [hl]
  let next : LocalVerifierSampler.Line (K M) s → PMF (LocalVerifierSampler.Line (K M) s × K M) :=
    fun l => (bitUniform (K M)).map fun u => (l,u)
  change (bitUniform (LocalVerifierSampler.Line (K M) s)).bind (next ∘ lineEquiv a b ha) =
    (bitUniform (LocalVerifierSampler.Line (K M) s)).bind next
  rw [← PMF.bind_map, bitUniform_map_equiv]

end

end HaltingLCS.NativeCVYInnerLineTransport

#print axioms HaltingLCS.NativeCVYInnerLineTransport.point_transport
#print axioms HaltingLCS.NativeCVYInnerLineTransport.ordinaryInnerLaw_transport
