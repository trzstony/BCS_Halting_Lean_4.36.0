import NativeActualRootSelectedProjections

/-! The actual selected root emitter presents the entire additive ambient
space, for any ordered nonempty coordinate array with a positive normalized
rational input law. No machine or registry hypothesis is used. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 330000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCodeMathematics

open Papers.LowTotalDegree.BCSHalting CVY.Weighted HaltingLCSCodeNamedPresentation
open CVYFullWordWalk (eval)
open NativeRootKernelChecks (Input labels compileInput)
open NativeRootMassArithmetic (Fraction)
open NativeActualRootSelectedModel (model)
open NativeCompleteHonestCatalogue (data emit)
open NativeKernelCompletePacketRuntime (packets)
open NativeCodeFourierTickets (forTable)
open NativeGeneralComparison (ticketLaw readyCatalogueLengths readyOccurrenceWord renameWord eval_renameWord)
open NativeActualRootSelectedProjections (genEquiv designatedOrdinal ticketTotal)

noncomputable section

attribute [local irreducible] packets compileInput data

variable (x : Input)
variable (w : Fin (labels x).length → Fraction) (μ : PMF (Fin (labels x).length))
variable (hm : List.ofFn w = (compileInput x).2)
variable (hwgt : ∀ i, NativeKernelRealDrawLaw.value (w i) = (μ i).toReal)
variable (hn : 0 < (labels x).length) (hw : ∀ z ∈ labels x, z.length = x.1)
variable (hnum : ∀ j, 0 < (w j).1) (hden : ∀ j, 0 < (w j).2)

local notation "R" => data x
local notation "E" => (emit R).2
local notation "L" => NativeCodeExtras.labels E
local notation "ps" => packets (compileInput x)
local notation "C" => model x w μ hm hwgt hn hw hnum hden
local notation "G" => genEquiv x w μ hm hwgt hn hw hnum hden
local notation "j" => designatedOrdinal x w hm hnum (μ.support_nonempty.choose)
local notation "fallback" => (j).cast (readyCatalogueLengths R)
local notation "p" => (ticketLaw (forTable ps) (ticketTotal x w μ hm hwgt hn hnum)).map
  (readyOccurrenceWord R ps fallback)

include hw hden in
theorem exact_group_from_selected :
    letI : Nonempty (ExtraIndex L) := ⟨.finish j⟩
    ∃ e : PresentedGroup (freeWord '' (completedLaw L p).support) ≃*
        Multiplicative (CVYBase.Binary (E).1),
      ∀ s, e (PresentedGroup.of s) = Multiplicative.ofAdd (generatorLabel L s) := by
  let _ : Nonempty (ExtraIndex L) := ⟨.finish j⟩
  apply completedLaw_identification
  intro r hr
  have hLift : liftWord L r ∈ (completedLaw L p).support := by
    rw [completedLaw_support]
    exact Or.inl ⟨r,hr,rfl⟩
  have hMapped : renameWord G (liftWord L r) ∈ (C).relatorLaw.support := by
    rw [NativeActualRootSelectedProjections.relatorLaw x w μ hm hwgt hn hw hnum hden]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨liftWord L r,hLift,rfl⟩
  have h := (C).honest (MonoidHom.id _) _ hMapped
  change eval (fun a => Multiplicative.ofAdd ((C).label a))
    (renameWord G (liftWord L r)) = 1 at h
  rw [eval_renameWord] at h
  have hlabels : (fun a => Multiplicative.ofAdd ((C).label a)) ∘ G =
      fun a => Multiplicative.ofAdd (generatorLabel L a) :=
    funext fun a => congrArg Multiplicative.ofAdd
      (NativeActualRootSelectedProjections.label x w μ hm hwgt hn hw hnum hden a)
  let f : Generator L → Multiplicative (CVYBase.Binary (E).1) :=
    fun a => Multiplicative.ofAdd (generatorLabel L a)
  have hEval : eval f (liftWord L r) = 1 :=
    (congrArg (fun F : Generator L → Multiplicative (CVYBase.Binary (E).1) =>
      eval F (liftWord L r)) hlabels.symm).trans h
  exact (eval_liftWord L f r).symm.trans hEval

end
end HaltingLCS.NativeStandaloneCodeMathematics

#print axioms HaltingLCS.NativeStandaloneCodeMathematics.exact_group_from_selected
