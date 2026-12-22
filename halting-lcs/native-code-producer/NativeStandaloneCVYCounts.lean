import NativeStandaloneCVY

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
attribute [local irreducible] HaltingLCS.NativeCVYDensePackets.densePackets HaltingLCS.NativeCVYInventory.geometry
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open NativeRootMassArithmetic (Fraction encFrac)
open NativeCVYDrawOccurrences NativeCVYLines NativeCVYDenseLocations
open NativeCVYDensePackets NativeCVYInventory NativeCVYExposureGeometry
open NativeCVYPacketProducer NativeCVYPrepared
open NativeKernelDraws (weightedNames)
open NativeCodeFourierTickets (encPacket Packet)
open NativeCVYPackets NativeCVYComparisonMaps NativeCVYPointLookup
open NativeCVYFullPacketLaw NativeCVYGeometryExact NativeCVYConcreteCodes
open Turing.MultiTapeTM ComputableInPolyTime

private theorem lenFlat {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h a (by simp),ih (fun x hx => h x (by simp [hx])),Nat.add_comm]

private theorem outer_len (p : NativeCVYDrawOccurrences.Input) :
    (outer p).length =
      outerLines p.1 + (p.2.filter (fun i => 0 < i.2.1)).length * outerPoints p.1 := by
  unfold outer
  rw [List.length_append,lenFlat _ _ (outerPoints p.1) (fun a _ => by simp [pointedAt])]
  simp [ordinaryOuter]

private theorem at_outer_len (p : Context) (hp : 0 < fieldSize p.1) :
    (atOuter p).length =
      innerLines p.1 * fieldSize p.1 + fieldSize p.1 * (innerPoints p.1 * fieldSize p.1) := by
  have hH : (hidden (fieldSize p.1)).length = fieldSize p.1 := by
    simp only [NativeCVYDrawOccurrences.hidden,nonzeroParameters,List.length_cons,List.length_map,List.length_range]
    omega
  have hP : (parameters p).length = fieldSize p.1 := by
    unfold parameters
    split <;> simp only [pointedParameters,nonzeroParameters,allParameters,List.length_cons,
      List.length_map,List.length_range]
    omega
  have hO : (ordinary p).length = innerLines p.1 * fieldSize p.1 := by
    unfold ordinary
    rw [lenFlat _ _ (fieldSize p.1) (fun a _ => by simp [ordinaryAt]),List.length_range]
  have hB : (probe p).length = fieldSize p.1 * (innerPoints p.1 * fieldSize p.1) := by
    unfold probe
    rw [lenFlat _ _ (innerPoints p.1 * fieldSize p.1) (fun t _ => by
      unfold probeAt
      rw [lenFlat _ _ (fieldSize p.1) (fun z _ => by simpa [options] using hH),List.length_range]),hP]
  rw [atOuter,List.length_append,hO,hB]

private theorem drawCount (p : NativeCVYDrawOccurrences.Input) (hp : 0 < fieldSize p.1) :
    (draws p).length = (outer p).length *
      (innerLines p.1 * fieldSize p.1 + fieldSize p.1 * (innerPoints p.1 * fieldSize p.1)) := by
  unfold draws
  exact lenFlat _ _ _ (fun j _ => at_outer_len (p.1,j) hp)

private theorem all_positive (n : ℕ) :
    ((weightedNames (List.replicate n ((1,1) : ℕ × ℕ))).filter (fun i => 0 < i.2.1)).length = n := by
  have hh : ∀ a ∈ weightedNames (List.replicate n ((1,1) : ℕ × ℕ)), 0 < a.2.1 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨p,hp,rfl⟩
    have hpos : ∀ p ∈ (List.replicate n ((1,1) : ℕ × ℕ)).zipIdx, 0 < p.1.1 := by
      rw [List.forall_mem_zipIdx']
      intro j hj
      simp
    exact hpos p hp
  rw [List.filter_eq_self.mpr (fun a ha => by simpa using hh a ha)]
  simp [weightedNames]

#eval IO.eprintln "CVY resources: list count"
private theorem compare_output (w : List Fraction) :
    (compile w).2.length ≤ (compile (List.replicate w.length ((1,1) : ℕ × ℕ))).2.length := by
  simp only [compile,List.length_replicate]
  let c := countsOf (geometry (w.length,nativeLocations w.length))
  change (densePackets (w.length,weightedNames w)).length ≤ _
  have hlen (p : List PointMass) :
      (densePackets (w.length,p)).length = (draws (c,p)).length := by
    have hh := congrArg List.length (densePacketPayloads_exact (n := w.length) p)
    simpa only [List.length_map,c] using hh
  rw [hlen,hlen]
  change (draws (c,weightedNames w)).length ≤ (draws (c,weightedNames (List.replicate w.length (1,1)))).length
  obtain ⟨S⟩ := exists_emitted w.length
  have hq : 0 < fieldSize c := by
    unfold c
    rw [fieldSize_eq S]
    positivity
  rw [drawCount _ hq,drawCount _ hq,outer_len,outer_len,all_positive]
  have hf := List.length_filter_le (l := weightedNames w) (p := fun i => decide (0 < i.2.1))
  have hw : (weightedNames w).length = w.length := by simp [weightedNames]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right
    (outerPoints c) (hf.trans_eq hw)) (outerLines c))

#eval IO.eprintln "CVY resources: polynomial count"
private theorem referenceCount_polytime :
    ComputableInPolyTime (fun n : ℕ => (compile (List.replicate n ((1,1) : ℕ × ℕ))).2.length)
      encUnary encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ => List.replicate n ((1,1) : ℕ × ℕ))
      encUnary (encList encFrac) :=
    ComputableInPolyTime.replicate id' (const (1,1))
  exact (length_list encPacket).comp (compile_polytime.snd'.comp h)

theorem tests_polynomial :
    ∃ P : Polynomial ℕ, ∀ w, (compile w).2.length ≤ P.eval ((encUnary w.length).length) := by
  obtain ⟨c,d,hP⟩ := referenceCount_polytime.polyBounded_length.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun w => (compare_output w).trans ?_⟩
  simpa [encUnary] using hP w.length


end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.tests_polynomial
