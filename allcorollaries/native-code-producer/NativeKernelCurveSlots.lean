import NativeKernelBitSlots
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveVector
import NativeKernelLineTable

/-! A curve with prescribed first residue labels: retain original node
occurrences, evaluate at every allowed residue label in order, and
cross the resulting point list with all binary-linear field masks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeKernelCurveSlots

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open ProjectionPCPFieldBitNativeCurveScalar ProjectionPCPFieldBitNativeCurveVector
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeKernelBitNames HaltingLCS.NativeConcreteKernel
open HaltingLCS.NativeKernelLineTable (fieldOrderList fieldOrderList_wire)

abbrev Input := (ℕ × ((ℕ × ℕ) × List Bool)) × (List (List Bool) × (List PointWords × PointWords))
def encPoints : List PointWords ↪ List Bool := encList pointWordsEncoding
def encScalars : List (List Bool) ↪ List Bool := encList encBits
def encInput : Input ↪ List Bool :=
  encPair (encPair encNat (encPair (encPair encUnary encUnary) encBits))
    (encPair encScalars (encPair encPoints pointWordsEncoding))

def nodeCount (x : Input) := x.2.2.1.length

def query (x : Input × List Bool) : VectorQuery :=
  let p := x.1
  (((p.1.2.1.1,p.1.2.1.2,p.1.2.2),x.2),
    (p.2.1.take (nodeCount p)).zip p.2.2.1,p.2.2.2)

theorem query_polytime :
    ComputableInPolyTime query (encPair encInput encBits) vectorQueryEncoding := by
  have x := fst encInput encBits
  have ht := snd encInput encBits
  have hn := (length_list pointWordsEncoding).comp x.snd'.snd'.fst'
  have hns := listTakeWithInput x.snd'.fst' hn
  have hz := (ComputableInPolyTime.zip encBits pointWordsEncoding).comp (hns.prod x.snd'.snd'.fst')
  exact ((x.fst'.snd'.fst'.fst'.prod (x.fst'.snd'.fst'.snd'.prod x.fst'.snd'.snd')).prod ht).prod
    (hz.prod x.snd'.snd'.snd')

def pointsAt (x : Input) : List PointWords :=
  (x.2.1.drop (nodeCount x)).map fun t => nativeCurveVector (query (x,t))

theorem pointsAt_polytime : ComputableInPolyTime pointsAt encInput encPoints := by
  have x : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hn := (length_list pointWordsEncoding).comp x.snd'.snd'.fst'
  exact mapWithInput (listDropWithInput x.snd'.fst' hn) (nativeCurveVector_polytime.comp query_polytime)

def ordinaryProof (x : Input) : NativeKernelBitSlots.Input :=
  ((x.1.1,x.1.2.1.2),pointsAt x,x.2.1)

theorem ordinaryProof_polytime :
    ComputableInPolyTime ordinaryProof encInput NativeKernelBitSlots.encInput := by
  have x : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  exact (x.fst'.fst'.prod x.fst'.snd'.fst'.snd').prod (pointsAt_polytime.prod x.snd'.fst')

def proofSlots (x : Input) : List ℕ :=
  NativeKernelBitSlots.proofSlots (ordinaryProof x)

theorem proofSlots_polytime : ComputableInPolyTime proofSlots encInput (encList encNat) :=
  NativeKernelBitSlots.proofSlots_polytime.comp ordinaryProof_polytime

def linkSlots (x : Input × ℕ) : List ℕ :=
  NativeKernelBitSlots.linkSlots (ordinaryProof x.1,x.2)

theorem linkSlots_polytime : ComputableInPolyTime linkSlots (encPair encInput encNat) (encList encNat) :=
  NativeKernelBitSlots.linkSlots_polytime.comp
    ((ordinaryProof_polytime.comp (fst encInput encNat)).prod (snd encInput encNat))

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d p : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact ((Modulus M).Monic)]
  [Fact ((Modulus M).natDegree = k)]

def actual (n budget : ℕ) (values : Fin p → Fin d → K M) (noise : Fin d → K M) : Input :=
  ((n,(budget,k),residueBoolWord M),Cslib.BitString.enumList k,
    List.ofFn (fun i => pointWord M (values i)),pointWord M noise)

theorem nodes_count (n budget : ℕ) (values : Fin p → Fin d → K M) (noise : Fin d → K M) :
    nodeCount (actual M n budget values noise) = p := by simp [nodeCount,actual]

theorem actual_node_wire (hs : p ≤ Fintype.card (K M)) :
    (Cslib.BitString.enumList k).take p = List.ofFn (fun i : Fin p => wire M (firstLabels M hs i)) := by
  have hp := hs.trans_eq (nativeField_card M)
  rw [Cslib.BitString.enumList_eq_ofFn]
  apply List.ext_getElem (by simp [min_eq_left hp])
  intro j hj hj'
  let i : Fin p := ⟨j,by simpa using hj'⟩
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [firstLabels_wire M hs i]
  have hjp : j < p := by simpa using hj'
  exact (Cslib.BitString.lowBits_eq_ofFn_equivFin_symm k ⟨j,hjp.trans_le hp⟩).symm

theorem query_exact (n budget : ℕ) (values : Fin p → Fin d → K M) (noise : Fin d → K M)
    (u : K M) (hs : p ≤ Fintype.card (K M)) :
    query (actual M n budget values noise,wire M u) =
      vectorQuery M budget (fun i => residueEncode M Fact.out Fact.out (firstLabels M hs i))
        (fun i j => residueEncode M Fact.out Fact.out (values i j))
        (fun j => residueEncode M Fact.out Fact.out (noise j)) (residueEncode M Fact.out Fact.out u) := by
  simp only [query,nodes_count]
  rw [show (actual M n budget values noise).2.1 = Cslib.BitString.enumList k from rfl,actual_node_wire M hs]
  unfold actual vectorQuery pointWord wire
  congr 2
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_zip,List.getElem_ofFn]

theorem points_exact (n budget : ℕ) (values : Fin p → Fin d → K M) (noise : Fin d → K M)
    (hk : 0 < k) (hb : 2^k ≤ nativeLayoutFieldBudget budget)
    (hl : M.get (Fin.last k) = 1) (hs : p ≤ Fintype.card (K M)) :
    pointsAt (actual M n budget values noise) =
      ((fieldOrderList M).drop p).map (fun t => pointWord M (ProjectionPCPCurves.point
        (firstLabels M hs) values noise t)) := by
  unfold pointsAt
  rw [nodes_count]
  change ((Cslib.BitString.enumList k).drop p).map _ = _
  rw [← fieldOrderList_wire M, ← List.map_drop, List.map_map]
  apply List.map_congr_left
  intro u _
  change nativeCurveVector (query (actual M n budget values noise,wire M u)) = _
  rw [query_exact M n budget values noise u hs]
  have hi : Function.Injective (fun i => residueDecode M
      (residueEncode M Fact.out Fact.out (firstLabels M hs i))) := by
    simp only [residueDecode_encode]
    exact (firstLabels M hs).injective
  simpa only [residueDecode_encode,pointWord,wire,ProjectionPCPFieldBitNativeLineCandidateExact.encodePoint] using
    nativeCurveVector_exact M hk hb hl Fact.out Fact.out
      (fun i => residueEncode M Fact.out Fact.out (firstLabels M hs i))
      (fun i j => residueEncode M Fact.out Fact.out (values i j))
      (fun j => residueEncode M Fact.out Fact.out (noise j))
      (residueEncode M Fact.out Fact.out u) hi

end
end HaltingLCS.NativeKernelCurveSlots

#print axioms HaltingLCS.NativeKernelCurveSlots.proofSlots_polytime
#print axioms HaltingLCS.NativeKernelCurveSlots.linkSlots_polytime
#print axioms HaltingLCS.NativeKernelCurveSlots.points_exact
