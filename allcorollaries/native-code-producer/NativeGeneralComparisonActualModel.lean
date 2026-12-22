import NativeGeneralComparisonModelFromRows
import NativeGeneralComparisonConcreteCatalogue
import NativeGeneralComparisonNativeHonesty
import NativeGeneralComparisonFieldBounds
import NativeCompleteHonestCatalogue

/-! The end-to-end model splice for the actual ordered catalogue and
packet list. The remaining premises are statements about the native
runtime data, not extra hypotheses of analytical stability. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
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

theorem denseTables_of_basis_bits (x : Ready)
    (g : Binary x.1.1.length →ₗ[ZMod 2] Word n)
    (hLen : ∀ i : Fin x.1.1.length, (fromCoefficientViews (x.1.1.get i,x.1.2)).length = n)
    (hBits : ∀ i : Fin x.1.1.length,
      rowVec n (fromCoefficientViews (x.1.1.get i,x.1.2)) = g (Pi.single i 1)) :
    tables x.1 = denseBasisRows g := by
  apply List.ext_getElem (by simp [tables,denseBasisRows])
  intro j hj hj'
  let i : Fin x.1.1.length := ⟨j,by simpa [tables] using hj⟩
  simp only [tables,List.getElem_map,denseBasisRows,List.getElem_ofFn]
  exact ((rowOf_rowVec n (fromCoefficientViews (x.1.1.get i,x.1.2)) (hLen i)).symm).trans
    (congrArg rowOf (hBits i))

theorem states_of_denseTables (x : Ready) (g : Binary x.1.1.length →ₗ[ZMod 2] Word n)
    (hTables : tables x.1 = denseBasisRows g) :
    states x.1 = denseBasisStates g := by
  have he : states x.1 = (tables x.1).map forBits := by
    simp only [states,stateAt,tables,List.map_map,Function.comp_def]
  rw [he,hTables,denseBasisRows,denseBasisStates,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,forBits,actualAssignment,rowOf,List.length_ofFn]

def actualModelFromReady (x : Ready) (qInput : Fin l → Fin n)
    (v : Fin l → Binary x.1.1.length) (μ : PMF (Fin l))
    (g : Binary x.1.1.length →ₗ[ZMod 2] Word n)
    (hg : ∀ a r, restrict V r (g a) ∈ V.legal r)
    (hEval : ∀ a i, g a (qInput i) = a ⬝ᵥ v i)
    (p : PMF R)
    (hRob : Robust V p (prescribedCode v) μ qInput (concreteConstant * concreteConstant))
    (hWidth : x.2.1.1 = n)
    (hTables : tables x.1 = denseBasisRows g)
    (hKeys : ∀ d ∈ x.2.1.2,
      (expose (actualGeom n,d.1)).1.1 ∈ Set.range (realAliceKey P) ∧
      (expose (actualGeom n,d.1)).1.2 ∈ Set.range (realBobKey P))
    (hViews : ∀ t ∈ x.2.2, ∃ r, t = views r) (hTags : ∀ r, viewCode r = (views r).2.1)
    (hN : (emit x).1.Nodup)
    (hQuestionBudgets : ∀ q ∈ questions x, 2^q.2.1 ≤ nativeLayoutFieldBudget q.1)
    (hInputsInCatalogue : ∀ i, (true,NativeCVYPackets.bobBitID (qInput i).val,[true]) ∈
      (emit x).1)
    (ps : List Packet) (budget : CombinedTest V F₀ m₀ s₀ → ℕ)
    (hPacketCoverage : ∀ q ∈ ps,
      2 ^ NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1 ∧
      q.2.2.1.1.length = q.2.1.2.2.1 ∧ q.2.2.1.2.length = q.2.1.2.2.2 ∧
      (∀ z : Mask, z.length = q.2.1.2.2.1 → z.any id = true → (false,q.1.1,z) ∈ (emit x).1) ∧
      (∀ z : Mask, z.length = q.2.1.2.2.2 → z.any id = true → (true,q.1.2,z) ∈ (emit x).1))
    (hCore : ∀ f : PacketCore → ℝ, expectation (ps.map (fun u => (getCore u,u.2.2.2))) f =
      bitRealExpect ((combinedLaw V p (mixedLaw V p qInput μ) (concreteLocations M)
        (bitOuterDim_pos n) (bitInnerDim_pos n)).map
        (reparamCombined (V := V) M (actualReparam M)))
          (fun t => f (typedPacketCore C AID BID (budget t) t))) :
    NativeStableRootCode.Model v μ := by
  let qs := questions x
  let rootCode := produce (x.1.1.length,qs)
  let c := rootCode.1
  let E := rootCode.2
  have hc : E.2.length = c.length := (catalogue_lengths (x.1.1.length,qs)).symm
  have hRows (q) (hq : q ∈ qs) :
      actualQuestionRows C AID BID g hg (aliceLinear P) (bobLinear P) q := by
    change q ∈ _ ++ _ at hq
    rcases List.mem_append.mp hq with h | h
    · exact cvyQuestions_typed P V viewCode views w hw he g hg (x.1,x.2.1)
        hWidth (states_of_denseTables x g hTables) hKeys q h
    · rw [hTables] at h
      exact shortQuestions_typed P V viewCode views w hw he g hg x.2.2 hViews hTags q h
  let L := catalogueReadout C AID BID g hg (aliceLinear P) (bobLinear P)
    qs hN hRows hQuestionBudgets
  let enc := nameEmbedding C AID BID
  have hMem (i : Fin l) : enc (bitTag C m₀ (qInput i)) ∈ c := by
    change nameWire C AID BID (bitTag C m₀ (qInput i)) ∈ c
    rw [actualBitTag_name P viewCode C]
    exact hInputsInCatalogue i
  let inputA (i : Fin l) := designatedOrdinal c E hc enc (bitTag C m₀ (qInput i)) (hMem i)
  have hIn (i : Fin l) : L.incl (inputA i) = bitTag C m₀ (qInput i) :=
    designatedOrdinal_exact c E hc enc L.incl L.name_at _ (hMem i)
  have hLabels (i : Fin l) : NativeCodeExtras.labels E (inputA i) = v i := by
    rw [L.label_at,hIn]
    exact label_bitTag C g hg (aliceLinear P) (bobLinear P) v qInput hEval i
  have hn := manuscript_field_soundness_bounds M
  exact modelFromEmittedRows M c E hc v μ C (actualReparam M) p qInput hRob (concreteLocations M)
    (bitOuterDim_pos n) (bitInnerDim_pos n) (b := bitOuterTestDegree n) (by rfl)
    (Or.inr hn.1) (Or.inr hn.2) AID BID L.incl L.name_at inputA hIn _
    L.label_at hLabels ps budget (fun q hq => (hPacketCoverage q hq).1)
    (forTable_word_support c ps hPacketCoverage) hCore (fun z hz =>
      native_valid_fourier P C (chart_lambda_one M V s₀ views w hw he) g hg p
        (mixedLaw V p qInput μ) z hz)

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.actualModelFromReady
#print axioms HaltingLCS.NativeGeneralComparison.denseTables_of_basis_bits
