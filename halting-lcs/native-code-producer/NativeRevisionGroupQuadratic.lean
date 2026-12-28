import NativeQuadraticEndToEndEvidence
import NativeHaltingDecisionCore
import NativeBitWireREComplete
import NativeRevisionGroupDenseBridge

/-! The length-three marked group reduction uses the exact new quadratic
serialized occurrence list, retaining both duplicates and marked generator.
Ordinal indices come from the active name inventory, never unary encodings
of potentially enormous sparse name indices. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
open scoped BigOperators Matrix.Norms.Frobenius
namespace HaltingLCS.NativeRevisionGroupQuadratic
open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows
open NativeActualRootPackets (RawInput encRaw halts_iff_periodic)
open NativeHaltingLCSSpecification (halts)
open NativeRevisionQuadraticCompiler NativeQuadraticEncodedFidelity
open NativeRevisionGenericBackend NativeQuadraticAnalytic
open NativeRevisionWireTransportCore (extendAssign extendAssign_comp)
open NativeCodeScopedTags (Name encName)
open NativeRevisionGroupSplit
open NativeRevisionGroupCompactWire (compact compact_polytime inventory ordinal ordinal_lt ordinal_inj)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
noncomputable section

abbrev actualZ (p : RawInput) :=
  z (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p

def denseWire (p : RawInput) : Wire := compact (actualZ p)

theorem denseWire_polytime : ComputableInPolyTime denseWire encRaw encWire :=
  (compact_polytime encName).comp (NativeQuadraticJoinedCompiler.outputData_polytime _ _)

variable {A : Type} [DecidableEq A] (x : NativeCodeWeightedJoin.EncodedInput A)

theorem names_inventory (a : Names x) : a.val ∈ inventory x := by
  have h : a.val ∈ ((x.1.flatMap (fun y => y.1.map Prod.fst)) ++ x.2.map Prod.fst) :=
    List.mem_toFinset.mp a.property
  simpa only [inventory, List.mem_append, or_comm] using h

theorem dense_positive (h : FiniteSeparation (rels x) (marker x)) :
    finiteQuotient (compact x).2.1 (compact x).2.2 :=
  NativeRevisionGroupCompactWire.dense_positive x (wire x) (names_inventory x)
    (rels x) (marker x) (rels_exact x) (marker_exact x) h

theorem dense_negative (δ : ℝ) (hν : ∀ i, 0 ≤ weights x i)
    (hmass : ∑ i, weights x i = 1)
    (h : NativeRevisionWireTransportCore.AssignmentGap (rels x) (marker x) (weights x) δ)
    (α : ℚ) (hα : 0 < α) (hαδ : (α : ℝ)^2 < δ) :
    RawObstruction (compact x) α :=
  NativeRevisionGroupCompactWire.dense_negative x (wire x) (names_inventory x)
    (rels x) (marker x) (rels_exact x) (marker_exact x) (weights x) δ hν hmass h α hα hαδ

theorem raw_marker_positive (p : RawInput) : ∃ a, (actualZ p).2 = [(a,false)] := by
  let C := NativeQuadraticEndToEndEvidence.evidence
    (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p
  have h := C.marker
  unfold ExactMarker at h
  have he := marker_exact (actualZ p)
  change NativeRevisionWireTransportCore.rename (wire (actualZ p)) (marker (actualZ p)) =
    (actualZ p).2 at he
  change NativeRevisionWireTransportCore.rename (wire (actualZ p)) (marker (actualZ p)) =
    NativeRevisionWireTransportCore.rename C.joinWire (jointMarker C.law) at h
  rw [he] at h
  exact ⟨C.joinWire (.inl (.inr ⟨QuadraticSelected.markerPair manuscriptRank manuscriptRank_gt,
    C.law.markIndex⟩)), by simpa [jointMarker,publicMarker,NativeRevisionWireTransportCore.rename,
      NativeQuadraticAnalytic.rename] using h⟩

theorem dense_reduction : ∃ α : ℚ, 0 < α ∧ ∀ p,
    (halts p → RawYes 5 (denseWire p)) ∧ (¬ halts p → RawNo 5 α (denseWire p)) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_quadratic_separation
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
  obtain ⟨α,hα,hαδ⟩ := exists_rat_btwn (Real.sqrt_pos.2 hδ)
  have hα' : 0 < α := by exact_mod_cast hα
  have hstrict : (α : ℝ)^2 < δ := by
    calc
      _ < (Real.sqrt δ)^2 := pow_lt_pow_left₀ hαδ hα.le (by decide)
      _ = _ := Real.sq_sqrt hδ.le
  refine ⟨α,hα',?_⟩
  intro p
  let C := NativeQuadraticEndToEndEvidence.evidence
    (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p
  have hv : WireValid 5 (denseWire p) := NativeRevisionGroupCompactWire.compact_valid _ (fun i => by
    rw [← rels_length]; exact rel_short C i) (raw_marker_positive p)
  refine ⟨fun hp => ⟨hv,dense_positive _ (raw_positive C.law (wire (actualZ p)) C.joinWire
    (rels (actualZ p)) (marker (actualZ p)) C.support C.marker
    ((halts_iff_periodic _ _ p).mp hp))⟩, fun hn => ⟨hv,?_⟩⟩
  change RawObstruction (compact (actualZ p)) α
  refine dense_negative (actualZ p) δ (fun i => (C.positive i).le) (weights_total C) ?_ α hα' hstrict
  exact NativeRevisionWireTransportCore.exact_negative (wire (actualZ p)) C.joinWire
    (rels (actualZ p)) (marker (actualZ p)) (weights (actualZ p))
    (jointWord C.law.registry C.law.bases C.law.literal) (jointMarker C.law)
    (jointTicketWeight C.law.registry C.law.bases C.law.rational) δ C.marker C.expected
    (semantic_negative C.law δ hSep (fun hp => hn ((halts_iff_periodic _ _ p).mpr hp)))

open NativeTableInterpreterCodec
open NativeGridFeasibility.LiteralWire (binary_unpack_rec)
theorem marked_group_re_complete_three : ∃ α : ℚ, 0 < α ∧
    REPred Search.AcceptsRaw ∧ (∀ a, RawYes 3 a → Search.AcceptsRaw a) ∧
    (∀ a, RawNo 3 α a → ¬ Search.AcceptsRaw a) ∧
    ∀ P : List Bool → Prop, REPred P → ∃ f : List Bool → Wire,
      ComputableInPolyTime f encBits encWire ∧
      ∀ x, (P x → RawYes 3 (f x)) ∧ (¬ P x → RawNo 3 α (f x)) := by
  obtain ⟨α,hα,hDense⟩ := dense_reduction
  refine ⟨α/3,re_complete_three_of_old α hα ?_⟩
  intro P hP
  have hQ : REPred (fun n => P (unpack n)) := Partrec.comp hP binary_unpack_rec.to_comp
  obtain ⟨r,hr,hsem⟩ := NativeHaltingLCSSpecification.re_halts_poly hQ
  refine ⟨denseWire ∘ r ∘ pack,denseWire_polytime.comp (hr.comp pack_polytime),?_⟩
  intro x
  have hs : halts (r (pack x)) ↔ P x := by simpa only [unpack_pack] using hsem (pack x)
  exact ⟨fun hp => (hDense _).1 (hs.mpr hp),fun hn => (hDense _).2 (fun h => hn (hs.mp h))⟩

/-- On genuinely finite generator alphabets, the exact same output codes
satisfy the marked group promise. -/
theorem finite_marked_group_re_complete_three : ∃ α : ℚ, 0 < α ∧
    REPred Search.AcceptsRaw ∧ (∀ a, TypedYes 3 a → Search.AcceptsRaw a) ∧
    (∀ a, TypedNo 3 α a → ¬ Search.AcceptsRaw a) ∧
    ∀ P : List Bool → Prop, REPred P → ∃ f : List Bool → Wire,
      ComputableInPolyTime f encBits encWire ∧
      ∀ x, (P x → TypedYes 3 (f x)) ∧ (¬ P x → TypedNo 3 α (f x)) := by
  obtain ⟨α,hα,hRE,hY,hN,hHard⟩ := marked_group_re_complete_three
  refine ⟨α,hα,hRE,fun a h => hY a (typedYes_iff.mp h),
    fun a h => hN a (typedNo_iff.mp h),?_⟩
  intro P hP
  obtain ⟨f,hf,hs⟩ := hHard P hP
  exact ⟨f,hf,fun x => ⟨fun hp => typedYes_iff.mpr ((hs x).1 hp),
    fun hp => typedNo_iff.mpr ((hs x).2 hp)⟩⟩

end
end HaltingLCS.NativeRevisionGroupQuadratic

#print axioms HaltingLCS.NativeRevisionGroupQuadratic.marked_group_re_complete_three

#print axioms HaltingLCS.NativeRevisionGroupQuadratic.finite_marked_group_re_complete_three
