import NativeStableRootCode

/-! Complete an arbitrary finite chart's exact Fourier law with the
already verified partial-sum and basis relators. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace HaltingLCS.NativeStableRootCode

open Matrix Papers.LowTotalDegree.BCSHalting CVY CVY.Weighted
open CVYBase (Binary hsSq hsSq_nonneg)
open HaltingLCSCodeNamedPresentation
open CVYFullWordWalk (Word eval)
open scoped BigOperators

noncomputable section

def ofFourier {n l : ℕ} (v : Fin l → Binary n) (μ : PMF (Fin l))
    {Γ S : Type} [Fintype Γ] [Fintype S] (g : Γ → Binary n) [Nonempty (ExtraIndex g)]
    (input : Fin l → Γ) (hinput : ∀ i, g (input i) = v i)
    (p : PMF S) (word : S → Word Γ)
    (hRat : HasRationalMass μ → HasRationalMass p)
    (hLen : ∀ s, (word s).length ≤ 4)
    (hValid : ∀ w ∈ (p.map word).support,
      eval (fun a => Multiplicative.ofAdd (g a)) w = 1)
    (hStable : ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
      (U : Γ → unitary (Matrix D D ℂ)),
      ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
        bitRealExpect μ (fun j => hsSq ((U (input j)).val -
          (π (Multiplicative.ofAdd (v j))).val)) ≤
        (HaltingLCSCodePresentation.absoluteConstant / 2) *
          ∑ s, (p s).toReal * hsSq ((eval U (word s)).val - 1)) : Model v μ := by
  classical
  refine {
    Gen := Generator g
    finiteGen := inferInstance
    label := generatorLabel g
    designated := fun j => .original (input j)
    designated_label := hinput
    relatorLaw := completedLaw g (p.map word)
    finiteLaw := ?_
    rationalLaw := fun h => completedLaw_rational g p word (hRat h)
    relator_length := ?_
    honest := completedLaw_valid g (p.map word) hValid
    stable := ?_ }
  · apply completedLaw_support_finite
    rw [PMF.support_map]
    exact (Set.toFinite _).image _
  · apply completedLaw_length
    intro w hw
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff word p w).mp hw
    exact hLen s
  · intro D _ _ _ U
    let cost (w : Word (Generator g)) := hsSq ((eval U w).val - 1)
    obtain ⟨π,hπ⟩ := hStable (fun a => U (.original a))
    refine ⟨π,hπ.trans ?_⟩
    have hh := completedLaw_expect_bound g p word cost (fun _ => hsSq_nonneg _)
    simp only [cost,eval_liftWord] at hh
    have hnonneg : 0 ≤ HaltingLCSCodePresentation.absoluteConstant / 2 :=
      div_nonneg HaltingLCSCodePresentation.absoluteConstant_nonneg (by norm_num)
    apply (mul_le_mul_of_nonneg_left hh hnonneg).trans_eq
    ring

end
end HaltingLCS.NativeStableRootCode

#print axioms HaltingLCS.NativeStableRootCode.ofFourier
