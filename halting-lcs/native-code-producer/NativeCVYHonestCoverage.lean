import NativeCVYHonestCatalogue

/-! The emitted CVY question catalogue covers both questions of each
indexed draw, with the exact packet widths and no duplicate name tags. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeCVYHonestCatalogue

open NativeCVYHonestState NativeCVYHonestAnswers NativeCVYPackets NativeCVYInventory
open NativeCVYExposureGeometry NativeCVYDrawOccurrences NativeCVYLines
open NativeHonestDualCatalogue
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)
open Papers.LowTotalDegree.BCSHalting.CVY (bitGridSide_ge_four)
open HaltingLCS.NativeCodeFourierWords (Mask)

def visibleTag (q : Question) : Bool × ℕ := (q.2.2.1,q.2.2.2.1)

theorem visibleTag_question (c : Common) (k : Key) :
    visibleTag (question (c,k)) = keyTag k := by
  cases k <;> rfl

theorem fromDraws_visibleTags_nodup (p : Build) :
    ((fromDraws p).map visibleTag).Nodup := by
  change ((buildQuestions (prepareBuild p)).map visibleTag).Nodup
  rw [buildQuestions,List.map_map]
  change (((prepareBuild p).2).map (fun k => visibleTag (question ((prepareBuild p).1,k)))).Nodup
  simp only [visibleTag_question]
  exact (distinctKeys_nodup _).map keyTag_injective

theorem fromDraws_contains_pair (p : Build) (r : Occurrence) (hr : r ∈ p.2.2) :
    let c := (prepareBuild p).1
    let e := expose (actualGeom p.2.1,r.1)
    aliceQuestion (c,e.1.1) ∈ fromDraws p ∧ bobQuestion (c,e.1.2) ∈ fromDraws p := by
  dsimp only
  refine ⟨(fromDraws_mem _ _).mpr ⟨r,hr,.inl _,?_,rfl⟩,
    (fromDraws_mem _ _).mpr ⟨r,hr,.inr _,?_,rfl⟩⟩ <;>
    simp [drawKeys]

/-- The bit flag is computed from the draw, but is exactly the
designated-bit branch of the public Bob question. -/
theorem exposed_bobWidth (g : Geom) (r : Outer × Local) :
    bobWidth (g,(expose (g,r)).1.2) =
    if (expose (g,r)).2.2 then 1 else (fieldParams g).1 := by
  obtain ⟨j,x | ⟨t,z,u⟩⟩ := r
  · rfl
  · cases u with
    | some f => rfl
    | none =>
      cases j with
      | inl l => rfl
      | inr iv =>
        by_cases ht : t = 0 <;>
          simp [expose,probeTest,directTest,directBob,directPointed,bobWidth,ht] <;> rfl

theorem fromDraws_packet_names_widths (p : Build) (r : Occurrence) :
    let c := (prepareBuild p).1
    let g := actualGeom p.2.1
    let e := expose (g,r.1)
    let q := packetFor ((g,maskBudget p.2.1),r)
    visibleTag (aliceQuestion (c,e.1.1)) = (false,2*q.1.1) ∧
      (aliceQuestion (c,e.1.1)).2.1 = q.2.1.2.2.1 ∧
      visibleTag (bobQuestion (c,e.1.2)) = (true,q.1.2) ∧
      (bobQuestion (c,e.1.2)).2.1 = q.2.1.2.2.2 := by
  dsimp only
  refine ⟨rfl,rfl,rfl,?_⟩
  exact exposed_bobWidth _ _

private theorem fieldBits_positive (n : ℕ) : 0 < manuscriptFieldBits n := by
  have hg := bitGridSide_ge_four n
  have h : 1 < manuscriptTarget n := (show 1 < Papers.LowTotalDegree.BCSHalting.CVY.bitGridSide n by omega).trans_le (le_max_left ..)
  exact Nat.clog_pos (by decide) h

private theorem budget_le_enumeration (n : ℕ) :
    maskBudget n ≤ nativeLayoutFieldBudget (maskBudget n) := by
  unfold nativeLayoutFieldBudget
  omega

theorem aliceQuestion_maskBudget (n : ℕ) (rs : List State) (a : AliceKey) :
    2 ^ (aliceQuestion ((((actualGeom n,maskBudget n),rs),a))).2.1 ≤
      nativeLayoutFieldBudget (maskBudget n) := by
  let s := manuscriptDim (n,true)
  let k := manuscriptFieldBits n
  change 2^((s+1)*k) ≤ _
  have h : (s+1)*k ≤ k*(s+3) := by
    rw [Nat.mul_comm (s+1) k]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ((Nat.pow_le_pow_right (by decide) h).trans (scalarWidth_admitted n)).trans
    (budget_le_enumeration n)

theorem bobQuestion_maskBudget (n : ℕ) (rs : List State) (b : BobKey) :
    2 ^ (bobQuestion ((((actualGeom n,maskBudget n),rs),b))).2.1 ≤
      nativeLayoutFieldBudget (maskBudget n) := by
  let s := manuscriptDim (n,true)
  let k := manuscriptFieldBits n
  have h₁ : 1 ≤ k := fieldBits_positive n
  have h₂ : k ≤ k*(s+3) := Nat.le_mul_of_pos_right _ (by omega)
  have h : (bobQuestion ((((actualGeom n,maskBudget n),rs),b))).2.1 ≤ k := by
    rcases b with j | c | i <;> first | exact le_rfl | exact h₁
  exact ((Nat.pow_le_pow_right (by decide) (h.trans h₂)).trans (scalarWidth_admitted n)).trans
    (budget_le_enumeration n)

theorem fromDraws_covers_masks (p : Build) (r : Occurrence) (hr : r ∈ p.2.2) :
    let c := (prepareBuild p).1
    let e := expose (actualGeom p.2.1,r.1)
    let a := aliceQuestion (c,e.1.1)
    let b := bobQuestion (c,e.1.2)
    (∀ v : Mask, v.length = a.2.1 → v.any id = true →
      ((false,a.2.2.2.1,v),label (a,v)) ∈ ordered (fromDraws p)) ∧
    (∀ v : Mask, v.length = b.2.1 → v.any id = true →
      ((true,b.2.2.2.1,v),label (b,v)) ∈ ordered (fromDraws p)) := by
  dsimp only
  obtain ⟨ha,hb⟩ := fromDraws_contains_pair p r hr
  unfold ordered
  constructor <;> intro v hw hv <;> apply List.mem_flatMap.mpr
  · exact ⟨_,ha,entries_mem _ (aliceQuestion_maskBudget _ _ _) v hw hv⟩
  · exact ⟨_,hb,entries_mem _ (bobQuestion_maskBudget _ _ _) v hw hv⟩

/-- Positive input-ticket masses always expose their original Bob key.
The concrete draw uses direction index zero, outer parameter zero and
the absent hidden-parameter branch. -/
theorem pointedTicket_has_draw (g : Geom) (μ : List PointMass) (x : PointMass)
    (hx : x ∈ μ) (hpos : 0 < x.2.1)
    (ho : 0 < outerPoints (countsOf g)) (hi : 0 < innerPoints (countsOf g)) :
    ∃ r ∈ draws (countsOf g,μ), (expose (g,r.1)).1.2 = .inr (.inr x.1) := by
  let outerTicket : WeightedOuter :=
    (.inr (x.1,0),mul x.2 (unitMass (2 * outerPoints (countsOf g))))
  let c : Context := (countsOf g,outerTicket)
  let u : Parameter := (0,unitMass 2)
  let w : HaltingLCS.NativeRootMassArithmetic.Fraction :=
    mul (mul (mul outerTicket.2 u.2) (unitMass (2 * innerPoints (countsOf g)))) (unitMass 2)
  refine ⟨((.inr (x.1,0),.inr (0,0,none)),w),?_,?_⟩
  · unfold draws
    apply List.mem_flatMap.mpr
    refine ⟨outerTicket,?_,?_⟩
    · unfold outer
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa using hpos⟩,?_⟩
      exact List.mem_map.mpr ⟨0,List.mem_range.mpr ho,rfl⟩
    · unfold atOuter
      apply List.mem_append_right
      unfold probe
      refine List.mem_flatMap.mpr ⟨u,?_,?_⟩
      · change u ∈ parameters c
        simp [parameters,isPointed,c,outerTicket,u,pointedParameters]
      · unfold probeAt
        refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr hi,?_⟩
        unfold options
        exact List.mem_map.mpr ⟨(none,unitMass 2),List.mem_cons_self,rfl⟩
  · rfl

theorem pointedTicket_designatedKey (p : Build) (μ : List PointMass) (x : PointMass)
    (hd : p.2.2 = draws (countsOf (actualGeom p.2.1),μ))
    (hx : x ∈ μ) (hpos : 0 < x.2.1)
    (ho : 0 < outerPoints (countsOf (actualGeom p.2.1)))
    (hi : 0 < innerPoints (countsOf (actualGeom p.2.1))) :
    (true,bobBitID x.1,[true]) ∈ (emitCatalogue p).1 := by
  obtain ⟨r,hr,hkey⟩ := pointedTicket_has_draw (actualGeom p.2.1) μ x hx hpos ho hi
  have hr' : r ∈ p.2.2 := hd.symm ▸ hr
  have h := (fromDraws_covers_masks p r hr').2
  rw [hkey] at h
  have hh := h [true] rfl rfl
  change (true,bobBitID x.1,[true]) ∈ (ordered (fromDraws p)).map Prod.fst
  exact List.mem_map.mpr ⟨_,hh,rfl⟩

end HaltingLCS.NativeCVYHonestCatalogue

#print axioms HaltingLCS.NativeCVYHonestCatalogue.fromDraws_visibleTags_nodup
#print axioms HaltingLCS.NativeCVYHonestCatalogue.fromDraws_packet_names_widths
#print axioms HaltingLCS.NativeCVYHonestCatalogue.fromDraws_covers_masks

#print axioms HaltingLCS.NativeCVYHonestCatalogue.pointedTicket_has_draw

#print axioms HaltingLCS.NativeCVYHonestCatalogue.pointedTicket_designatedKey
