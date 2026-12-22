import NativeFreshRegisterAcceptedScore
import NativeSequentialMixedWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister

open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators ComplexOrder
noncomputable section

variable {d E : Type*} [Fintype d] [DecidableEq d] [Fintype E] [DecidableEq E]

def instrumentBranches (V : Verifier) (w : Input) (hw : V.WellFormed)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ) :
    List (ℚ × Matrix (GlobalData (Fin (V.provers w)) d) (GlobalData (Fin (V.provers w)) d) ℂ) :=
  (V.acceptedPaths w).attach.flatMap (fun l =>
    (refinements Prod.fst (taggedAccepted (d := d) (E := E) V w hw l)).toList.map
      (fun m => ((V.seedCount w : ℚ)⁻¹,localOldPath K m)))

theorem instrumentBranches_energy (V : Verifier) (w : Input) (hw : V.WellFormed)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ)
    (v : GlobalData (Fin (V.provers w)) d → ℂ) :
    accumulatedEnergy (instrumentBranches V w hw K) v / energy v =
      instrumentScore V w hw K v := by
  classical
  unfold accumulatedEnergy instrumentBranches instrumentScore
  congr 1
  rw [List.map_flatMap]
  generalize (V.acceptedPaths w).attach = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
    congr 1
    simp only [List.map_map,Function.comp_apply]
    rw [Finset.mul_sum]
    let s := refinements (A := Fin (V.answerCount w) × E) Prod.fst (taggedAccepted (d := d) (E := E) V w hw l)
    let f (m : List (LocalEvent (Fin (V.provers w)) (Clock V w) ℕ
        (Fin (V.answerCount w) × E))) :=
      (↑((V.seedCount w : ℚ)⁻¹) : ℝ) * energy (localOldPath K m *ᵥ v)
    change (Multiset.map f (Multiset.ofList s.toList)).sum = (Multiset.map f s.val).sum
    rw [show Multiset.ofList s.toList = s.val from Finset.coe_toList s]

def instrumentMixedScore (V : Verifier) (w : Input) (hw : V.WellFormed)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ)
    (ρ : Matrix (GlobalData (Fin (V.provers w)) d) (GlobalData (Fin (V.provers w)) d) ℂ) : ℝ :=
  ((instrumentBranches V w hw K).map fun b => (b.1 : ℝ) * (b.2 * ρ * b.2ᴴ).trace.re).sum

theorem readoutDim_pos [Nonempty d] (V : Verifier) (w : Input) (fixed : Clock V w)
    (a₀ : Fin (V.answerCount w) × E) :
    0 < readoutDim (d := d) (E := E) V w fixed := by
  let : Nonempty (NonReadout d (Clock V w) E (V.answerCount w) fixed) :=
    ⟨(Classical.choice ‹Nonempty d›,a₀.2,fun _ => a₀)⟩
  exact Nat.mul_pos Fintype.card_pos (Nat.zero_lt_of_lt a₀.1.isLt)

theorem mixed_instrument_physicalWinAbove [Nonempty d] (V : Verifier) (w : Input)
    (hw : V.WellFormed) (a₀ : Fin (V.answerCount w) × E)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ)
    (hK : ∀ h, ∑ a, (K h a)ᴴ * K h a = 1)
    (ρ : Matrix (GlobalData (Fin (V.provers w)) d) (GlobalData (Fin (V.provers w)) d) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (t : ℝ)
    (ht : t < instrumentMixedScore V w hw K ρ) :
    physicalWinAbove V t w := by
  obtain ⟨v,hv,hvt⟩ := mixed_strict_witness (instrumentBranches V w hw K) ρ hρ htr t ht
  change t < accumulatedEnergy (instrumentBranches V w hw K) v / energy v at hvt
  rw [instrumentBranches_energy] at hvt
  obtain ⟨U,hU,z,hz,hscore⟩ := simulate_accepted_score V w hw a₀ K hK v
  have hne : z ≠ 0 := by
    intro he
    have hp : 0 < energy v := energy_pos hv
    rw [he] at hz
    simp [energy] at hz
    change 0 < ∑ i, Complex.normSq (v i) at hp
    rw [← hz] at hp
    exact (lt_irrefl _ hp)
  exact ⟨_,readoutDim_pos V w (rankSlot V w 0) a₀,U, hU,z,hne,by rwa [hscore]⟩

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.mixed_instrument_physicalWinAbove
