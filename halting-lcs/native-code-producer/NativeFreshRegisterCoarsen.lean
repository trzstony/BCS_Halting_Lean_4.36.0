import NativeFreshRegisterPath

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 350000
namespace HaltingLCS.NativeFreshRegister

open Matrix
open scoped BigOperators

noncomputable section

variable {d T A J : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

/-- Distinct complete records make the hidden refined branches orthogonal.
This applies to arbitrary unnormalized states and to arbitrary finite
subsets of refinement paths consistent with one public transcript. -/
theorem coarsen_energy (r : J → T → A) (hr : Function.Injective r)
    (v : J → d → ℂ) (s : Finset J) :
    energy (∑ j ∈ s, recordEmbed (r j) *ᵥ v j) = ∑ j ∈ s, energy (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih]
    let a := recordEmbed (r j) *ᵥ v j
    let b := ∑ k ∈ s, recordEmbed (r k) *ᵥ v k
    change energy (a+b) = energy (v j) + energy b
    rw [← embedEnergy (r j) (v j)]
    unfold energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change Complex.normSq (a i + b i) = Complex.normSq (a i) + Complex.normSq (b i)
    by_cases hi : i.2 = r j
    · have hb : b i = 0 := by
        unfold b
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro k hk
        rw [embedVector]
        have hne : i.2 ≠ r k := by
          intro he
          exact hj (hr (hi.symm.trans he) ▸ hk)
        simp [hne]
      simp [hb]
    · have ha : a i = 0 := by simp [a,embedVector,hi]
      simp [ha]

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.coarsen_energy
