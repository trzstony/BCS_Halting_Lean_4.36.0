import NativeStandaloneCodeOperational

/-! Specialize arbitrary-assignment stability to an emitted physical
word law without rewriting through the large selected-model constructor. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeStandaloneCodeWireStability

open Matrix
open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeNamedPresentation
open CVYBase (Binary hsSq)
open NativeStandaloneCodeInput NativeStandaloneLawSmoothing
open NativeStandaloneCodeSelectedFidelity
open NativeStandaloneCodeOperational
open NativeRootKernelChecks (Input labels)

noncomputable section

attribute [local irreducible] selectedModel wireLaw encodedGenerator smoothInput

variable (x : Input)
variable (hn : 0 < x.2.length)
variable (hden : ∀ r ∈ x.2, 0 < r.2.2)
variable (hsum : (x.2.map (fun t => NativeKernelRealDrawLaw.value t.2)).sum = 1)
variable (hwidth : ∀ r ∈ labels x, r.length = x.1)
local notation "C" => selectedModel x hn hden hsum hwidth
local notation "g" => encodedGenerator x hn hden hsum hwidth
local notation "ν" => wireLaw x hn hden hsum hwidth

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
abbrev Unitary := unitary (Matrix D D ℂ)

def defect {A : Type} (U : A → Unitary (D := D)) (r : CVYFullWordWalk.Word A) : ℝ :=
  hsSq ((CVYFullWordWalk.eval U r).val - 1)

theorem defect_expectation (U : NativeCodeExtras.Gen → Unitary (D := D)) :
    realExpect ν (defect U) = realExpect (C).relatorLaw (defect (U ∘ g)) := by
  let f : CVYFullWordWalk.Word (C).Gen → NativeCodeExtras.Word :=
    fun r => r.map (Prod.map g id)
  have h := wireLaw_exact x hn hden hsum hwidth
  have hef (r : CVYFullWordWalk.Word (C).Gen) : (defect U ∘ f) r = defect (U ∘ g) r := by
    have he : CVYFullWordWalk.eval U (f r) = CVYFullWordWalk.eval (U ∘ g) r :=
      NativeGeneralComparison.eval_renameWord g U r
    exact congrArg (fun u : Unitary (D := D) => hsSq (u.val - 1)) he
  calc
    _ = realExpect ((C).relatorLaw.map f) (defect U) :=
      congrArg (fun p => realExpect p (defect U)) h
    _ = realExpect (C).relatorLaw (defect U ∘ f) :=
      realExpect_finite_push (C).relatorLaw (C).finiteLaw f (defect U)
    _ = _ := congrArg (realExpect (C).relatorLaw) (funext hef)

/-- Stability on actual emitted raw tags, with the original unsmoothed
input law and the law of the normalized physical occurrence list. -/
theorem stability_on_wire (U : NativeCodeExtras.Gen → Unitary (D := D)) :
    ∃ π : Multiplicative (Binary
          (NativeActualRootHonestLinear.ambientWidth (smoothInput x))) →* Unitary (D := D),
      bitRealExpect (originalLaw x hsum) (fun i =>
        hsSq ((U (g ((C).designated i))).val -
          (π (Multiplicative.ofAdd (NativeActualRootHonestLinear.label (smoothInput x) i))).val)) ≤
      (2 * HaltingLCSCodePresentation.absoluteConstant) * realExpect ν (defect U) := by
  obtain ⟨π,h⟩ := stability_for_original x hn hden hsum hwidth (U ∘ g)
  refine ⟨π,?_⟩
  have e := defect_expectation x hn hden hsum hwidth U
  exact h.trans_eq (congrArg (fun t => (2 * HaltingLCSCodePresentation.absoluteConstant) * t) e.symm)

end
end HaltingLCS.NativeStandaloneCodeWireStability

#print axioms HaltingLCS.NativeStandaloneCodeWireStability.defect_expectation
#print axioms HaltingLCS.NativeStandaloneCodeWireStability.stability_on_wire
