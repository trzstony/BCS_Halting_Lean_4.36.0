import NativeGeneralLawBundle
import NativeJoinedLift

/-! The semantic occurrence packet is read back from the exact emitted
numeric weighted list, with no permutation, no quotient of duplicate
words and no choice of new row weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NativeCodeWeightedJoin
open HaltingLCS.LiteralTests (supportedWeight)
open scoped BigOperators

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)
local notation "D" => A.registry
local notation "B" => A.bases

variable {Γ : Type}
variable (e : Function.Embedding (JointName A.registry) Γ)
variable (raw : Rows Γ)

local notation "trialWord" => jointWord D B A.literal
local notation "μ" => jointWeight D B A.rational

/-- Positivity and typed support are required for every individual
encoded occurrence, not just for the distinct words in the support. -/
def NumericLawEvidence : Prop :=
  (∀ z ∈ raw, 0 < NativeCodeWeightedJoin.value z) ∧
  (∀ z ∈ raw, ∃ a : JointTicket D B, renameWord e (trialWord a) = z.1) ∧
  (∀ c : NativeCodeWeightedJoin.Word Γ → ℚ,
    expect c raw = ∑ a : JointTicket D B, μ a * c (renameWord e (trialWord a)))

section
variable {A e raw}

theorem NumericLawEvidence.positive (H : NumericLawEvidence A e raw) :
    ∀ z ∈ raw, 0 < NativeCodeWeightedJoin.value z := H.1

theorem NumericLawEvidence.covered (H : NumericLawEvidence A e raw) :
    ∀ z ∈ raw, ∃ a : JointTicket D B, renameWord e (trialWord a) = z.1 := H.2.1

theorem NumericLawEvidence.cost (H : NumericLawEvidence A e raw) :
    ∀ c : NativeCodeWeightedJoin.Word Γ → ℚ,
      expect c raw = ∑ a : JointTicket D B, μ a * c (renameWord e (trialWord a)) := H.2.2

theorem NumericLawEvidence.mass_total (H : NumericLawEvidence A e raw) :
    (raw.map NativeCodeWeightedJoin.value).sum = 1 := by
  have hh := H.cost (fun _ => 1)
  simpa only [expect,mul_one,jointWeight_total] using hh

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

theorem NumericLawEvidence.validMass (H : NumericLawEvidence A e raw) {z : WeightedRow Γ}
    (hz : z ∈ raw) : HaltingLCS.NativeLocalTemplates.ValidMass z.2 := by
  have hP := H.positive z hz
  have hd : 0 < z.2.2 := by
    by_contra! h
    have h0 : z.2.2 = 0 := by omega
    simp [NativeCodeWeightedJoin.value,h0] at hP
  have hn (a : ℚ) (ha : a ∈ raw.map NativeCodeWeightedJoin.value) : 0 ≤ a := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact (H.positive v hv).le
  have hLe := list_member_le_sum (NativeCodeWeightedJoin.value z) _ hn (List.mem_map_of_mem hz)
  rw [H.mass_total] at hLe
  change (z.2.1 : ℚ) / z.2.2 ≤ 1 at hLe
  have h' : (z.2.1 : ℚ) ≤ z.2.2 :=
    (div_le_one₀ (by exact_mod_cast hd)).mp hLe
  exact ⟨hd, by exact_mod_cast h'⟩

theorem NumericLawEvidence.length_le (H : NumericLawEvidence A e raw) {z : WeightedRow Γ}
    (hz : z ∈ raw) : z.1.length ≤ 5 := by
  obtain ⟨a,ha⟩ := H.covered z hz
  rw [← ha,renameWord,List.length_map]
  exact jointWord_length D B A.literal A.interpret a

end

local instance : Nonempty (JointName D) :=
  ⟨.inl (.inr ⟨HaltingLCS.LiteralTests.markerPair r hr,A.markIndex⟩)⟩

private theorem lowerWord_encode (z : NativeCodeWeightedJoin.Word (JointName D)) :
    renameWord (lowerName e) (renameWord e z) = z := by
  simp only [renameWord,List.map_map]
  conv_rhs => rw [← List.map_id z]
  apply List.map_congr_left
  intro a _
  exact Prod.ext (lowerName_left e a.1) rfl

private def recovered : Rows (JointName D) := renameRows (lowerName e) raw

private theorem recovered_length : (recovered A e raw).length = raw.length :=
  List.length_map _

private theorem recovered_get (i : Fin (recovered A e raw).length) :
    (recovered A e raw).get i =
      renameRow (lowerName e) (raw.get (i.cast (recovered_length A e raw))) := by
  exact List.getElem_map (renameRow (lowerName e)) (l := raw) (i := i.val) (h := i.isLt)

private theorem recovered_positive (H : NumericLawEvidence A e raw)
    (i : Fin (recovered A e raw).length) :
    0 < NativeCodeWeightedJoin.value ((recovered A e raw).get i) := by
  let k : Fin raw.length := i.cast (recovered_length A e raw)
  have h := H.positive (raw.get k) (List.get_mem _ _)
  rw [recovered_get]
  exact h

private theorem recovered_coverage (H : NumericLawEvidence A e raw)
    (i : Fin (recovered A e raw).length) :
    ((recovered A e raw).get i).1 ∈ Set.range trialWord := by
  let k : Fin raw.length := i.cast (recovered_length A e raw)
  obtain ⟨a,ha⟩ := H.covered (raw.get k) (List.get_mem _ _)
  refine ⟨a,?_⟩
  have hh := (lowerWord_encode A e (trialWord a)).symm.trans (congrArg (renameWord (lowerName e)) ha)
  rw [recovered_get]
  exact hh

private theorem recovered_indicator (H : NumericLawEvidence A e raw) (a : NativeRelators A) :
    expect (wordIndicator A a) (recovered A e raw) =
      supportMass D B A.rational A.literal a := by
  classical
  rw [recovered,expect_rename,H.cost]
  simp only [Function.comp_apply,lowerWord_encode,wordIndicator,supportMass,supportedWeight,
    mul_ite,mul_one,mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : trialWord x = a.val
  · simp only [ite_eq_left hx]
  · simp only [ite_eq_right hx]

def numericPacket (H : NumericLawEvidence A e raw) : NativeOccurrencePacket A :=
  packedOccurrencePacket A (recovered A e raw)
    (recovered_positive A e raw H) (recovered_coverage A e raw H)
    (recovered_indicator A e raw H)

theorem numericPacket_count (H : NumericLawEvidence A e raw) :
    (numericPacket A e raw H).count = raw.length := recovered_length A e raw

theorem numericPacket_at (H : NumericLawEvidence A e raw)
    (i : Fin (numericPacket A e raw H).count) :
    let k := i.cast (numericPacket_count A e raw H)
    renameWord e (nativePresentationWord A (numericPacket A e raw H) i) = (raw.get k).1 ∧
      nativePresentationWeight A (numericPacket A e raw H) i = NativeCodeWeightedJoin.value (raw.get k) := by
  let k : Fin raw.length := i.cast (numericPacket_count A e raw H)
  change renameWord e ((recovered A e raw).get i).1 = (raw.get k).1 ∧
    NativeCodeWeightedJoin.value ((recovered A e raw).get i) =
      NativeCodeWeightedJoin.value (raw.get k)
  have hg : (recovered A e raw).get i = renameRow (lowerName e) (raw.get k) :=
    recovered_get A e raw i
  rw [hg]
  refine ⟨renameWord_roundtrip e (raw.get k).1 ?_,rfl⟩
  obtain ⟨j,hj⟩ := H.covered (raw.get k) (List.get_mem _ _)
  intro a ha
  rw [← hj] at ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨b.1,rfl⟩

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.NumericLawEvidence.mass_total
#print axioms HaltingLCS.NativeBasisParametricJoint.NumericLawEvidence.validMass
#print axioms HaltingLCS.NativeBasisParametricJoint.NumericLawEvidence.length_le
#print axioms HaltingLCS.NativeBasisParametricJoint.numericPacket
#print axioms HaltingLCS.NativeBasisParametricJoint.numericPacket_count
#print axioms HaltingLCS.NativeBasisParametricJoint.numericPacket_at
