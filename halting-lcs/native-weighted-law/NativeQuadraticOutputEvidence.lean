import NativeQuadraticRegistryAdapter
import NativeQuadraticExpectationTransport
import NativeRevisionQuadraticCompiler

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace HaltingLCS.NativeQuadraticOutputEvidence
open Papers.LowTotalDegree.BCSHalting
open NativeQuadraticAnalytic NativeQuadraticEncodedFidelity
open NativeRevisionQuadraticCompiler (ActualOutputEvidence z)
open NativeCodeScopedTags (Name encName)
open NativeLocalTemplates
open NativeCodeWeightedJoin (expect renameWord WeightedRow)
open NativeActualRootPackets (RawInput tiles marks)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)

noncomputable section
attribute [local irreducible] NativeQuadraticJoinedCompiler.outputData
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (L : QuadraticLiteralLaw (tiles eq es p) manuscriptRank manuscriptRank_gt (marks eq es p))
variable (e : JointName L.registry ↪ Name)

private theorem list_member_le_sum (z : ℚ) (w : List ℚ) (hn : ∀ a ∈ w, 0 ≤ a)
    (hz : z ∈ w) : z ≤ w.sum := by
  induction w with
  | nil => simp at hz
  | cons a w ih =>
    have ht : ∀ y ∈ w, 0 ≤ y := fun y hy => hn y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hz with hEq | hMem
    · subst z
      exact le_add_of_nonneg_right (List.sum_nonneg ht)
    · have h := ih ht hMem
      have ha : 0 ≤ a := hn a (List.mem_cons_self ..)
      simpa only [List.sum_cons] using h.trans (le_add_of_nonneg_left ha)

private theorem valid_mass (raw : NativeCodeWeightedJoin.Rows Name)
    (H : NumericLawEvidence L e raw) {a : WeightedRow Name} (ha : a ∈ raw) :
    ValidMass a.2 := by
  have hP := H.1 a ha
  have hd : 0 < a.2.2 := by
    by_contra! h
    have h0 : a.2.2 = 0 := by omega
    simp [NativeCodeWeightedJoin.value,h0] at hP
  have hn (b : ℚ) (hb : b ∈ raw.map NativeCodeWeightedJoin.value) : 0 ≤ b := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact (H.1 v hv).le
  have htotal : (raw.map NativeCodeWeightedJoin.value).sum = 1 := by
    have hh := H.2.2 (fun _ => 1)
    simpa only [expect,mul_one,jointTicketWeight_total] using hh
  have hLe := list_member_le_sum (NativeCodeWeightedJoin.value a) _ hn (List.mem_map_of_mem ha)
  rw [htotal] at hLe
  change (a.2.1 : ℚ) / a.2.2 ≤ 1 at hLe
  have h' : (a.2.1 : ℚ) ≤ a.2.2 :=
    (div_le_one₀ (by exact_mod_cast hd)).mp hLe
  exact ⟨hd, by exact_mod_cast h'⟩

/-- The actual serialized output evidence follows from a numeric join
certificate on precisely the emitted rows (including their occurrence
multiplicities and raw fractions). -/
def outputEvidenceOfNumeric
    (H : NumericLawEvidence L e (z eq es p).1)
    (hm : renameWord e (jointMarker L) = (z eq es p).2) :
    ActualOutputEvidence eq es p where
  law := L
  joinWire := e
  support := by
    intro i
    obtain ⟨a,ha⟩ := H.2.1 _ (List.get_mem _ i)
    refine ⟨a,?_⟩
    change (rels (z eq es p) i).map (LocalWeighted.Rename.signedName (wire (z eq es p))) = _
    rw [rels_exact]
    exact ha.symm
  marker := by
    change (marker (z eq es p)).map (LocalWeighted.Rename.signedName (wire (z eq es p))) = _
    rw [marker_exact]
    exact hm.symm
  expected := by
    intro c
    let f (i : Fin (z eq es p).1.length) := ((z eq es p).1.get i).1
    let g (t : JointTicket L.registry L.bases) := rename e
      (jointWord L.registry L.bases L.literal t)
    have hr (c₀ : NativeCodeWeightedJoin.Word Name → ℚ) :
        (∑ i, weights (z eq es p) i * c₀ (f i)) =
        ∑ t, jointTicketWeight L.registry L.bases L.rational t * c₀ (g t) := by
      rw [← List.sum_ofFn]
      have hh := H.2.2 c₀
      rw [show List.ofFn (fun i => weights (z eq es p) i * c₀ (f i)) =
          ((z eq es p).1.map (fun a => NativeCodeWeightedJoin.value a * c₀ a.1)) from
        by
          simpa only [weights,f,ratMass,NativeCodeWeightedJoin.value,List.get_eq_getElem] using
            (List.ofFn_getElem_eq_map (z eq es p).1
              (fun a => NativeCodeWeightedJoin.value a * c₀ a.1))]
      exact hh
    have hreal := NativeQuadraticExpectationTransport.real_expect f g
      (weights (z eq es p)) (jointTicketWeight L.registry L.bases L.rational) hr c
    have hrel (i : Fin (z eq es p).1.length) : rename (wire (z eq es p))
        (rels (z eq es p) i) = f i := rels_exact (z eq es p) i
    simpa only [hrel,g] using hreal
  positive := by
    intro i
    change 0 < NativeCodeWeightedJoin.value ((z eq es p).1.get i)
    exact H.1 _ (List.get_mem _ i)
  valid := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact valid_mass eq es p L e _ H hx

#print axioms outputEvidenceOfNumeric
end
end HaltingLCS.NativeQuadraticOutputEvidence
