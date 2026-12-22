import GadgetPatterns
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-! Compact the *active* names of the weighted rows, keeping each row
occurrence, its RHS, and its rational mass. Numeric tags may be very
sparse, so the active alphabet, not the largest tag, governs the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 80000

namespace HaltingLCS.NativeLocalTemplates


def rowNames (r : NumRow) : List ℕ := [r.1,r.2.1,r.2.2.1]
def rawNames (rs : WeightedRows) : List ℕ := rs.flatMap fun r => rowNames r.1
def usedNames (rs : WeightedRows) : List ℕ :=
  (rawNames rs).eraseDupsBy fun a b => decide (a = b)

theorem usedNames_nodup (rs : WeightedRows) : (usedNames rs).Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_usedNames (rs : WeightedRows) (a : ℕ) :
    a ∈ usedNames rs ↔ ∃ r ∈ rs, a ∈ rowNames r.1 := by
  rw [usedNames, List.mem_eraseDupsBy_eq, rawNames, List.mem_flatMap]

def compactOne (ns : List ℕ) (x : NumRow × Weight) : NumRow × Weight :=
  (packetMap (firstIndex ns) x.1,x.2)

def compactRows (rs : WeightedRows) : WeightedRows := rs.map (compactOne (usedNames rs))

theorem compactRows_length (rs : WeightedRows) : (compactRows rs).length = rs.length :=
  List.length_map _

def activeDecode (rs : WeightedRows) : Fin (usedNames rs).length ↪ ℕ :=
  ⟨(usedNames rs).get, fun _ _ h => (List.nodup_iff_injective_get.mp (usedNames_nodup rs)) h⟩

theorem compactName_spec (rs : WeightedRows) (x : NumRow × Weight) (hr : x ∈ rs)
    (a : ℕ) (ha : a ∈ rowNames x.1) :
    ∃ i : Fin (usedNames rs).length,
      firstIndex (usedNames rs) a = i.val ∧ activeDecode rs i = a := by
  let h := firstIndex_spec (usedNames rs) a ((mem_usedNames rs a).mpr ⟨x,hr,ha⟩)
  refine ⟨⟨_,h.1⟩, rfl, ?_⟩
  change (usedNames rs)[firstIndex (usedNames rs) a] = a
  exact (List.getD_eq_getElem _ _ h.1).symm.trans h.2

theorem compactRow_exact (rs : WeightedRows) (x : NumRow × Weight) (hr : x ∈ rs) :
    ∃ a b c : Fin (usedNames rs).length,
      compactOne (usedNames rs) x = ((a.val,b.val,c.val,x.1.2.2.2),x.2) ∧
      (activeDecode rs a,activeDecode rs b,activeDecode rs c,x.1.2.2.2) = x.1 := by
  obtain ⟨a,ha,ha'⟩ := compactName_spec rs x hr x.1.1 (by simp [rowNames])
  obtain ⟨b,hb,hb'⟩ := compactName_spec rs x hr x.1.2.1 (by simp [rowNames])
  obtain ⟨c,hc,hc'⟩ := compactName_spec rs x hr x.1.2.2.1 (by simp [rowNames])
  refine ⟨a,b,c, ?_, ?_⟩
  · unfold compactOne packetMap
    rw [ha,hb,hc]
  · rw [ha',hb',hc']

end HaltingLCS.NativeLocalTemplates
