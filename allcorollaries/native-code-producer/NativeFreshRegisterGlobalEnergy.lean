import NativeFreshRegisterLocalPath

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister
open Matrix
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators

noncomputable section
variable {d T A P J : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [Fintype P] [DecidableEq P]
variable {H : Type*}

def globalSplit : GlobalMem P d T A ≃ GlobalData P d × GlobalRecord P T A where
  toFun i := (dataOf i,recordOf i)
  invFun x := withRecord x.2 x.1
  left_inv i := by funext p; exact Prod.eta _
  right_inv i := by rfl

theorem globalEmbed_vec (r : GlobalRecord P T A) (v : GlobalData P d → ℂ)
    (i : GlobalMem P d T A) :
    (globalEmbed r *ᵥ v) i = if recordOf i = r then v (dataOf i) else 0 := by
  classical
  by_cases h : recordOf i = r
  · simp [globalEmbed,Matrix.mulVec,dotProduct,globalEmbed_at,h,ite_mul,eq_comm]
  · simp [globalEmbed,Matrix.mulVec,dotProduct,globalEmbed_at,h]

theorem globalEmbed_energy (r : GlobalRecord P T A) (v : GlobalData P d → ℂ) :
    energy (globalEmbed r *ᵥ v) = energy v := by
  classical
  unfold energy
  rw [← Equiv.sum_comp (globalSplit (d := d) (T := T) (A := A) (P := P)).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [globalEmbed_vec]
  change (∑ x : GlobalRecord P T A, Complex.normSq (if x = r then v i else 0)) =
    Complex.normSq (v i)
  simp only [apply_ite Complex.normSq, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Summing private refinements before taking squared norm is the same
as the old instrument probabilities summed after squared norm. -/
theorem global_coarsen_energy (r : J → GlobalRecord P T A)
    (v : J → GlobalData P d → ℂ) (s : Finset J) (hr : Set.InjOn r ↑s) :
    energy (∑ j ∈ s, globalEmbed (r j) *ᵥ v j) = ∑ j ∈ s, energy (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy]
  | @insert j s hj ih =>
    have hs : Set.InjOn r ↑s := hr.mono (by
      intro x hx
      exact Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih hs]
    let a := globalEmbed (r j) *ᵥ v j
    let b := ∑ k ∈ s, globalEmbed (r k) *ᵥ v k
    change energy (a+b) = energy (v j) + energy b
    rw [← globalEmbed_energy (r j) (v j)]
    unfold energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change Complex.normSq (a i + b i) = Complex.normSq (a i) + Complex.normSq (b i)
    by_cases hi : recordOf i = r j
    · have hb : b i = 0 := by
        unfold b
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro k hk
        rw [globalEmbed_vec]
        have hne : recordOf i ≠ r k := by
          intro he
          exact hj (hr (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hk) (hi.symm.trans he) ▸ hk)
        simp [hne]
      simp [hb]
    · have ha : a i = 0 := by simp [a,globalEmbed_vec,hi]
      simp [ha]

theorem localPath_probability (a₀ : A) (K : H → A → Matrix d d ℂ)
    (U : H → Matrix (d × A) (d × A) ℂ)
    (hU : ∀ h a, ancillaProj d a * (U h * ancillaEmbed d a₀) =
      ancillaEmbed d a * K h a)
    (l : List (LocalEvent P T H A)) (hfresh : (l.map Prod.fst).Nodup)
    (v : GlobalData P d → ℂ) :
    energy (localNewPath U l *ᵥ (globalEmbed (fun _ : P => fun _ : T => a₀) *ᵥ v)) =
      energy (localOldPath K l *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,localPath_branch a₀ K U hU l hfresh,
    ← Matrix.mulVec_mulVec,globalEmbed_energy]

end
end HaltingLCS.NativeFreshRegister
