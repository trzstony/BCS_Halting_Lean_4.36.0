import NativeGeneralComparisonConcreteLabels
import NativeCVYHonestCatalogue

/-! The actual two-branch question list meets the typed catalogue-row
interface. Raw CVY IDs need only come from mathematical question keys;
no bijection between the private draw occurrence types is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open CVYBase (Binary)
open HaltingLCSCodeView (Views Word restrict)
open NativeCVYGeometryExact (Selected)
open NativeConcreteKernel (K)
open NativeCVYConcreteExposure (realAliceKey realBobKey)
open NativeCVYPackets (expose)
open NativeCVYInventory (maskBudget)
open NativeCVYHonestState (actualGeom)
open NativeCVYHonestCatalogue (Build states fromDraws fromDraws_mem prepareBuild drawKeys question)
open NativeCVYHonestConcrete (aliceLinear bobLinear)
open NativeActualComparisonChart (chart)
open NativeCVYLines (manuscriptFieldBits)
open NativeLegalViewPackets (CoefficientView)
open NativeOrderedViewFidelity (Witness)
open NativeHonestDualCatalogue (Question)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n u : ℕ} (P : Selected n)
local notation "M" => P.modulus
local notation "F₀" => K M
local notation "m₀" => bitOuterDim n
local notation "s₀" => bitInnerDim n

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨P.degree⟩

variable {R : Type} [Fintype R] (V : Views n R) (viewCode : R ↪ ℕ)
variable (views : R → CoefficientView) (w : ∀ r, Witness V r (views r))
variable (hw : ∀ r, (views r).2.2.2.1.2.2.length = (views r).2.2.1.length)
variable (he : 0 < manuscriptFieldBits n)
variable (g : Binary u →ₗ[ZMod 2] Word n) (hg : ∀ x r, restrict V r (g x) ∈ V.legal r)

local notation "C" => chart M V s₀ views w hw he
local notation "AID" => actualLeftCode P viewCode
local notation "BID" => actualRightCode P

theorem cvyQuestions_typed
    (build : Build) (hwid : build.2.1 = n)
    (hStates : states build.1 = denseBasisStates g)
    (hKeys : ∀ d ∈ build.2.2,
      (expose (actualGeom n,d.1)).1.1 ∈ Set.range (realAliceKey P) ∧
      (expose (actualGeom n,d.1)).1.2 ∈ Set.range (realBobKey P))
    (q : Question) (hq : q ∈ fromDraws build) :
    actualQuestionRows C AID BID g hg (aliceLinear P) (bobLinear P) q := by
  obtain ⟨d,hd,key,hkey,heq⟩ := (fromDraws_mem build q).mp hq
  have hc : (prepareBuild build).1 = ((actualGeom n,maskBudget n),denseBasisStates g) := by
    simp only [prepareBuild,hwid,hStates]
  rw [← heq,hc]
  rw [hwid] at hkey
  have h := hKeys d hd
  simp only [drawKeys,List.mem_cons,List.not_mem_nil,or_false] at hkey
  rcases hkey with hkey | hkey
  · subst key
    obtain ⟨a,ha⟩ := h.1
    rw [← ha]
    exact Or.inl ⟨.inl a,maskBudget n,cvy_aliceQuestion_chart P V viewCode views w hw he g hg a _⟩
  · subst key
    obtain ⟨b,hb⟩ := h.2
    rw [← hb]
    cases b with
    | inl b =>
      exact Or.inr ⟨.inl b,maskBudget n,cvy_bobFieldQuestion_chart P V views w hw he g b _⟩
    | inr i =>
      exact Or.inr ⟨.inr i,maskBudget n,cvy_bobBitQuestion_chart P V views w hw he g i _⟩

theorem shortQuestions_typed
    (vs : List CoefficientView)
    (hViews : ∀ v ∈ vs, ∃ r, v = views r)
    (hTags : ∀ r, viewCode r = (views r).2.1)
    (q : Question) (hq : q ∈ NativeShortHonestCatalogue.questions (vs,denseBasisRows g)) :
    actualQuestionRows C AID BID g hg (aliceLinear P) (bobLinear P) q := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  obtain ⟨r,rfl⟩ := hViews v hv
  exact Or.inl ⟨.inr r,(views r).1,
    shortQuestion_chart P V viewCode views w hw he g hg r (hTags r)⟩

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.cvyQuestions_typed
#print axioms HaltingLCS.NativeGeneralComparison.shortQuestions_typed
