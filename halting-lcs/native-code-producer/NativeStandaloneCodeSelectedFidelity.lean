import NativeStandaloneCodeInput
import NativeStandaloneCodeEmitter
import NativeStandaloneCodeMathematics
import NativeStandaloneCodeLaw
import NativeStandaloneCodeLabels

/-! The generic coordinate compiler and the selected-geometry mathematical
presentation refer to the same raw generator names and the same normalized
occurrence law, including when the input contains zero weights. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCodeSelectedFidelity

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeNamedPresentation
open NativeStandaloneCodeInput NativeStandaloneLawSmoothing
open NativeStandaloneCodeEmitter (compile positive designatedNames_get)
open NativeStandaloneCodeLaw (rawWord completed_mean rows_mass_pos rows_length)
open NativeRootKernelChecks (Input labels compileInput)
open NativeActualRootSelectedModel (outerSelection innerSelection)
open NativeActualRootSelectedProjections (genEquiv designatedOrdinal)
open NativeCompleteHonestCatalogue (data emit)
open NativeKernelCompletePacketRuntime (packets)
open NativeGeneralComparison (readyCatalogueLengths renameWord)

noncomputable section

attribute [local irreducible] data labels compileInput packets outerSelection innerSelection

variable (x : Input)
variable (hn : 0 < x.2.length)
variable (hden : ∀ r ∈ x.2, 0 < r.2.2)
variable (hsum : (x.2.map (fun t => NativeKernelRealDrawLaw.value t.2)).sum = 1)
variable (hwidth : ∀ r ∈ labels x, r.length = x.1)

local notation "X" => smoothInput x
local notation "n" => (labels X).length
local notation "R" => data X
local notation "E" => (emit R).2
local notation "L" => NativeCodeExtras.labels E
local notation "ps" => packets (compileInput X)
local notation "w" => smoothedWeight x
local notation "p" => smoothedLaw x hn hden hsum
local notation "hm" => smoothedWeights_exact x
local notation "hwgt" => smoothed_mass_exact x hn hden hsum
local notation "hn₁" => smoothed_count_positive x hn
local notation "hw" => smoothed_width x hwidth
local notation "hnum" => smoothed_num_positive x hden
local notation "hden₁" => smoothed_den_positive x hn hden
local notation "C" => selectedModel x hn hden hsum hwidth
local notation "G" => genEquiv X w p hm hwgt hn₁ hw hnum hden₁

local notation "d₀" =>
  designatedOrdinal X w hm hnum ((p).support_nonempty.choose)
local notation "d₁" => (d₀).cast (readyCatalogueLengths R)
local notation "θ" =>
  (NativeGeneralComparison.ticketLaw (NativeCodeFourierTickets.forTable ps)
    (NativeActualRootSelectedProjections.ticketTotal X w p hm hwgt hn₁ hnum)).map
      (NativeGeneralComparison.readyOccurrenceWord R ps d₁)

include hwidth in
theorem additive_group :
    letI : Nonempty (ExtraIndex L) := ⟨.finish d₀⟩
    ∃ e : PresentedGroup (freeWord '' (completedLaw L θ).support) ≃*
        Multiplicative (CVYBase.Binary (E).1),
      ∀ s, e (PresentedGroup.of s) = Multiplicative.ofAdd (generatorLabel L s) :=
  NativeStandaloneCodeMathematics.exact_group_from_selected X w p hm hwgt hn₁ hw hnum hden₁

def encodedGenerator : (C).Gen → NativeCodeExtras.Gen :=
  NativeCodeExtras.genOf E ∘ (G).symm

private theorem rawGenerator_injective : Function.Injective (NativeCodeExtras.genOf E) := by
  intro a b h
  cases a <;> cases b <;>
    first
    | exact congrArg Generator.original (Fin.ext (congrArg (fun k : NativeCodeExtras.Gen => k.2.1) h))
    | exact congrArg Generator.basis (Fin.ext (congrArg (fun k : NativeCodeExtras.Gen => k.2.1) h))
    | exact congrArg₂ Generator.auxiliary
        (Subtype.ext (Fin.ext (congrArg (fun k : NativeCodeExtras.Gen => k.2.1) h)))
        (Fin.ext (congrArg (fun k : NativeCodeExtras.Gen => k.2.2) h))
    | simp [NativeCodeExtras.genOf,NativeCodeExtras.original,
        NativeCodeExtras.basis,NativeCodeExtras.auxiliary] at h

theorem encodedGenerator_injective : Function.Injective (encodedGenerator x hn hden hsum hwidth) :=
  (rawGenerator_injective x).comp (G).symm.injective

theorem encoded_designated (i : Fin n) :
    encodedGenerator x hn hden hsum hwidth ((C).designated i) =
      (compile x).2.1[i.val]'(by
        change i.val < (NativeStandaloneCodeEmitter.designatedNames (emit R).1 n).length
        simp [NativeStandaloneCodeEmitter.designatedNames]) :=
  (NativeActualRootSelectedProjections.designated_raw X w p hm hwgt hn₁ hw hnum hden₁ i).trans
    (designatedNames_get (emit R).1 n i).symm

theorem encoded_label (g : (C).Gen) (i : Fin (E).1) :
    NativeBinarySelection.bitValue (NativeStandaloneCodeLabels.coordinate E
      (encodedGenerator x hn hden hsum hwidth g) i.val) = (C).label g i := by
  let r : Generator L := (G).symm g
  have h := NativeStandaloneCodeLabels.coordinate_exact E r i
  have h' := congrFun (NativeActualRootSelectedProjections.label X w p hm hwgt hn₁ hw hnum hden₁ r) i
  have he : G r = g := (G).apply_symm_apply g
  exact h.trans (h'.symm.trans (congrArg (fun b : (C).Gen => (C).label b i) he))

private theorem pmf_map_equiv_at {A B : Type} (u : PMF A) (e : A ≃ B) (a : A) :
    (u.map e) (e a) = u a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact ite_eq_right fun h => hb (e.injective h.symm)

private theorem realExpect_map_equiv {A B : Type} (u : PMF A) (e : A ≃ B) (c : B → ℝ) :
    realExpect (u.map e) c = realExpect u (c ∘ e) := by
  unfold realExpect
  rw [← e.tsum_eq (fun y => ((u.map e) y).toReal * c y)]
  simp only [pmf_map_equiv_at, Function.comp_apply]

private def wordEquiv {A B : Type} (e : A ≃ B) :
    CVYFullWordWalk.Word A ≃ CVYFullWordWalk.Word B :=
  Equiv.listEquivOfEquiv (e.prodCongr (Equiv.refl Bool))

theorem emitted_expectation (f : NativeCodeExtras.Word → ℚ) :
    (NativeCodeWeightedJoin.expect f (compile x).2.2 : ℝ) =
      realExpect (C).relatorLaw (fun z =>
        (f (z.map (Prod.map (encodedGenerator x hn hden hsum hwidth) id)) : ℝ)) := by
  let j := designatedOrdinal X w hm hnum ((p).support_nonempty.choose)
  let d := j.cast (readyCatalogueLengths R)
  let _ : Nonempty (ExtraIndex L) := ⟨.finish j⟩
  have cover := NativeActualReadyCoverage.ready_cover X (outerSelection X) w
    (innerSelection X w) hm hn₁ hnum
  have total := NativeActualRootSelectedProjections.ticketTotal X w p hm hwgt hn₁ hnum
  let u : PMF (CVYFullWordWalk.Word (Generator L)) :=
    completedLaw L ((NativeGeneralComparison.ticketLaw (NativeCodeFourierTickets.forTable ps) total).map
      (NativeGeneralComparison.readyOccurrenceWord R ps d))
  let e : CVYFullWordWalk.Word (Generator L) ≃ CVYFullWordWalk.Word (C).Gen := wordEquiv G
  let c : CVYFullWordWalk.Word (C).Gen → ℝ := fun z =>
    (f (z.map (Prod.map (encodedGenerator x hn hden hsum hwidth) id)) : ℝ)
  have hLaw : (C).relatorLaw = u.map e :=
    NativeActualRootSelectedProjections.relatorLaw X w p hm hwgt hn₁ hw hnum hden₁
  have hread (z : CVYFullWordWalk.Word (Generator L)) :
      (e z).map (Prod.map (encodedGenerator x hn hden hsum hwidth) id) = rawWord E z := by
    change (z.map (Prod.map G id)).map (Prod.map (NativeCodeExtras.genOf E ∘ (G).symm) id) =
      z.map (Prod.map (NativeCodeExtras.genOf E) id)
    rw [List.map_map]
    apply List.map_congr_left
    intro t _
    have hG := (G).symm_apply_apply t.1
    exact congrArg (fun a => (NativeCodeExtras.genOf E a,t.2)) hG
  calc
    _ = realExpect u (fun z => (f (rawWord E z) : ℝ)) := completed_mean R ps d cover total f
    _ = realExpect u (c ∘ e) :=
      congrArg (realExpect u) (funext fun z => (congrArg (fun a => (f a : ℝ)) (hread z)).symm)
    _ = realExpect (u.map e) c := (realExpect_map_equiv u e c).symm
    _ = _ := congrArg (fun ν => realExpect ν c) hLaw.symm

include hn hden hsum hwidth in
theorem compiled_mass_normalized :
    NativeCodeWeightedJoin.totalMass (compile x).2.2 = 1 := by
  have h := emitted_expectation x hn hden hsum hwidth (fun _ => 1)
  change (NativeCodeWeightedJoin.totalMass (compile x).2.2 : ℝ) =
    realExpect (C).relatorLaw (fun _ => (1 : ℝ)) at h
  unfold realExpect at h
  simp only [mul_one] at h
  rw [← ENNReal.tsum_toReal_eq ((C).relatorLaw.apply_ne_top), PMF.tsum_coe,
    ENNReal.toReal_one] at h
  exact_mod_cast h

theorem compiled_row_length (a : NativeCodeExtras.WordTicket) (ha : a ∈ (compile x).2.2) :
    a.1.length ≤ 4 :=
  rows_length R ps a ha

include hn hden in
private theorem packet_positive (q : NativeCodeFourierTickets.Packet) (hq : q ∈ ps) :
    0 < NativeRootMassArithmetic.value q.2.2.2 := by
  have h := NativeActualReadyCoverage.ready_packet_positive X (outerSelection X) w
    (innerSelection X w) hm hnum hden₁ q hq
  change 0 < (q.2.2.2.1 : ℚ) / (q.2.2.2.2 : ℚ)
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

include hn hden in
theorem compiled_row_positive (a : NativeCodeExtras.WordTicket) (ha : a ∈ (compile x).2.2) :
    0 < NativeCodeWeightedJoin.value a := by
  have cover := NativeActualReadyCoverage.ready_cover X (outerSelection X) w
    (innerSelection X w) hm hn₁ hnum
  exact rows_mass_pos R ps cover (packet_positive x hn hden) a ha

end
end HaltingLCS.NativeStandaloneCodeSelectedFidelity

#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.encoded_designated
#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.encoded_label
#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.emitted_expectation

#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.compiled_row_length
#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.compiled_row_positive

#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.encodedGenerator_injective

#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.compiled_mass_normalized

#print axioms HaltingLCS.NativeStandaloneCodeSelectedFidelity.additive_group
