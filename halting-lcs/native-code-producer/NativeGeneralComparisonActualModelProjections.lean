import NativeGeneralComparisonReadyGenerator
import NativeGeneralComparisonReadyTicketTotal

/-! The model splice keeps the emitted catalogue ordinals and the completed law
of the actual emitted Fourier occurrences. These projections expose that
information without reconstructing a distinct comparison presentation. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option profiler true
set_option maxRecDepth 6000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY.Weighted
open HaltingLCSCodeNamedPresentation (Generator ExtraIndex generatorLabel completedLaw)
open NativeCodeFourierTickets (forTable)
open NativeCVYOccurrenceLaw (mass)
open NativeCodeScopedTags (identify)

open CVY
open CVYBase (Binary)
open HaltingLCSCodeView (Views Word restrict Robust CombinedTest combinedLaw mixedLaw)
open HaltingLCSCodeRelations (prescribedCode)
open HaltingLCSKernelSampler (concreteConstant)
open Matrix
open NativeActualComparisonChart (chart chart_lambda_one)
open NativeConcreteKernel (K)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptFieldBits)
open NativeCVYDenseLocations (concreteLocations)
open NativeCVYDrawTransport (actualReparam)
open NativeCVYHonestState (actualGeom forBits)
open NativeCVYHonestAnswers (actualAssignment)
open NativeCVYHonestCatalogue (states stateAt)
open NativeCVYHonestConcrete (aliceLinear bobLinear)
open NativeCVYConcreteExposure (realAliceKey realBobKey)
open NativeCVYPackets (expose)
open NativeCompleteHonestCatalogue (Ready questions tables emit)
open NativeOrderedViewFidelity (Witness)
open NativeLegalViewPackets (CoefficientView)
open NativeHonestDualCatalogue (produce catalogue_lengths)
open NativeCodeFourierTickets (Packet)
open NativeCodeFourierWords (Mask rowOf)
open NativeBinarySelection (rowVec)
open NativeNestedHonestTable (fromCoefficientViews)
open NativeCVYOccurrenceLaw (expectation)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n l : ℕ} (P : Selected n)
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

local notation "C" => chart M V s₀ views w hw he
local notation "AID" => actualLeftCode P viewCode
local notation "BID" => actualRightCode P

private theorem renameWord_id (A : Type) :
    renameWord (id : A → A) = id := by
  funext w
  unfold renameWord
  change w.map (fun a => (a.1, a.2)) = w
  exact List.map_id w

variable (x : Ready)
variable (qInput : Fin l → Fin n)
variable (v : Fin l → Binary x.1.1.length)
variable (μ : PMF (Fin l))
variable (g : Binary x.1.1.length →ₗ[ZMod 2] Word n)
variable (hg : ∀ a r, restrict V r (g a) ∈ V.legal r)
variable (hEval : ∀ a i, g a (qInput i) = a ⬝ᵥ v i)
variable (p : PMF R)
variable (hRob : Robust V p (prescribedCode v) μ qInput (concreteConstant * concreteConstant))
variable (hWidth : x.2.1.1 = n)
variable (hTables : tables x.1 = denseBasisRows g)
variable (hKeys : ∀ d ∈ x.2.1.2,
      (expose (actualGeom n,d.1)).1.1 ∈ Set.range (realAliceKey P) ∧
      (expose (actualGeom n,d.1)).1.2 ∈ Set.range (realBobKey P))
variable (hViews : ∀ t ∈ x.2.2, ∃ r, t = views r)
variable (hTags : ∀ r, viewCode r = (views r).2.1)
variable (hN : (emit x).1.Nodup)
variable (hQuestionBudgets : ∀ q ∈ questions x, 2^q.2.1 ≤ nativeLayoutFieldBudget q.1)
variable (hInputsInCatalogue : ∀ i, (true,NativeCVYPackets.bobBitID (qInput i).val,[true]) ∈
      (emit x).1)
variable (ps : List Packet)
variable (budget : CombinedTest V (K P.modulus) (bitOuterDim n) (bitInnerDim n) → ℕ)
variable (hPacketCoverage : ∀ q ∈ ps,
      2 ^ NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1 ∧
      q.2.2.1.1.length = q.2.1.2.2.1 ∧ q.2.2.1.2.length = q.2.1.2.2.2 ∧
      (∀ z : Mask, z.length = q.2.1.2.2.1 → z.any id = true → (false,q.1.1,z) ∈ (emit x).1) ∧
      (∀ z : Mask, z.length = q.2.1.2.2.2 → z.any id = true → (true,q.1.2,z) ∈ (emit x).1))
variable (hCore : ∀ f : PacketCore → ℝ, expectation (ps.map (fun u => (getCore u,u.2.2.2))) f =
      bitRealExpect ((combinedLaw V p (mixedLaw V p qInput μ) (concreteLocations P.modulus)
        (bitOuterDim_pos n) (bitInnerDim_pos n)).map
        (reparamCombined (V := V) P.modulus (actualReparam P.modulus)))
          (fun t => f (typedPacketCore (chart P.modulus V (bitInnerDim n) views w hw he)
            (actualLeftCode P viewCode) (actualRightCode P) (budget t) t)))

local notation "actual" => actualModelFromReady P V viewCode views w hw he x qInput v μ
  g hg hEval p hRob hWidth hTables hKeys hViews hTags hN hQuestionBudgets hInputsInCatalogue
  ps budget hPacketCoverage hCore
local notation "tag" j => (true,NativeCVYPackets.bobBitID (qInput j).val,[true])
local notation "ordinal" j => readyActiveOrdinal x (tag j) (hInputsInCatalogue j)
local notation "fallback" => (ordinal (μ.support_nonempty.choose)).cast (readyCatalogueLengths x)
local notation "catalogueLabels" => NativeCodeExtras.labels (emit x).2

local notation "G" => readyModelGenEquiv P V viewCode views w hw he x qInput v μ
  g hg hEval p hRob hWidth hTables hKeys hViews hTags hN hQuestionBudgets hInputsInCatalogue
  ps budget hPacketCoverage hCore

/-- The relator PMF reads the actual Fourier tickets and completes their
ordinal words; no comparison between independently constructed laws is
assumed. The normalizer is a proof of the same emitted mass sum used by
the constructor. -/
theorem readyModel_relatorLaw
    (hTotal : ((forTable ps).map (fun a => mass a.2)).sum = 1) :
    letI : Nonempty (ExtraIndex catalogueLabels) := ⟨.finish (ordinal (μ.support_nonempty.choose))⟩
    (actual).relatorLaw =
      (completedLaw catalogueLabels ((ticketLaw (forTable ps) hTotal).map
        (readyOccurrenceWord x ps fallback))).map (renameWord (G)) := by
  let _ : Nonempty (ExtraIndex catalogueLabels) := ⟨.finish (ordinal (μ.support_nonempty.choose))⟩
  let L := completedLaw catalogueLabels ((ticketLaw (forTable ps) hTotal).map
    (readyOccurrenceWord x ps fallback))
  change L = L.map (renameWord (id : Generator catalogueLabels → Generator catalogueLabels))
  rw [renameWord_id, PMF.map_id]

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.readyModel_relatorLaw
