import JointDefect

set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators

namespace HaltingLCS.LiteralTests

noncomputable section
open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open HaltingLCSCodeNamedPresentation (realExpect)
open CVYBase (Binary hsSq hsSq_nonneg)

variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

abbrev JN := JointName (ExactRegistry T r hr mark)

local instance : Fintype (Set.range (actualJointWord T r hr mark)) := Fintype.ofFinite _

def wordDefect (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (w : Word (JN T r hr mark)) : ℝ :=
  hsSq ((value U w).val - 1)

def jointMean (U : JN T r hr mark → unitary (Matrix D D ℂ)) : ℝ :=
  ∑ x : Set.range (actualJointWord T r hr mark),
    (presentationWeight T r hr mark x : ℝ) * wordDefect T r hr mark U x.val

omit [Nonempty D] in
theorem actual_code_mean_eq (U : JN T r hr mark → unitary (Matrix D D ℂ)) (q : Root r hr) :
    realExpect (additiveTicketLaw T r hr mark q)
      (fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName (ExactRegistry T r hr mark) q) w).val - 1)) =
    ∑ a : CodeWord (ExactRegistry T r hr mark) q,
      (additiveTicketWeight T r hr mark q a : ℝ) *
        wordDefect T r hr mark U (actualJointWord T r hr mark (.inr ⟨q,a⟩)) := by
  classical
  let P := additiveTicketLaw T r hr mark q
  let C := CodeGen (ExactRegistry T r hr mark) q
  let c : CVYFullWordWalk.Word C → ℝ :=
    fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName (ExactRegistry T r hr mark) q) w).val - 1)
  let f := fun w => (P w).toReal * c w
  have hf : Function.support f ⊆ P.support := by
    intro w h
    by_contra hn
    have hz : P w = 0 := by simpa [PMF.mem_support_iff] using hn
    apply h
    simp [f, hz]
  change ∑' w, f w = _
  rw [← tsum_subtype_eq_of_support_subset hf]
  let : Fintype P.support := jointCodeWordFintype (ExactRegistry T r hr mark) q
  rw [tsum_fintype (L := SummationFilter.unconditional _) (fun w : P.support => f w.val)]
  apply Finset.sum_congr rfl
  intro a _
  have hm : (P a.val).toReal = (additiveTicketWeight T r hr mark q a : ℝ) :=
    massRat_toReal _ _ _
  dsimp only [f]
  rw [hm]
  congr 1
  change c a.val = hsSq ((value U (rename (codeName (ExactRegistry T r hr mark) q) a.val)).val - 1)
  rw [value_rename_joint, value_eq_cvy_eval]

theorem actual_pair_stability (U : JN T r hr mark → unitary (Matrix D D ℂ)) (q : Root r hr) :
    ∃ π : Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ),
      bitRealExpect ((ExactRegistry T r hr mark).law q)
        (fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
          (π (Multiplicative.ofAdd (codeVector (ExactRegistry T r hr mark) q j))).val)) ≤
        (HaltingLCSCodePresentation.absoluteConstant * (2 * Fintype.card (Root r hr))) *
          jointMean T r hr mark U := by
  let S := ExactRegistry T r hr mark
  obtain ⟨π, hπ⟩ := HaltingLCSCodePresentation.stability (codeVector S q) (S.law q)
    (U ∘ codeName S q)
  refine ⟨π, ?_⟩
  have hb := actual_per_pair_code_defect_le T r hr mark (wordDefect T r hr mark U)
    (fun _ => hsSq_nonneg _) q
  rw [← actual_code_mean_eq T r hr mark U q] at hb
  have hc := mul_le_mul_of_nonneg_left hb HaltingLCSCodePresentation.absoluteConstant_nonneg
  rw [← mul_assoc] at hc
  have hcd (j : Fin (S.width q)) :
      codeName S q (HaltingLCSCodePresentation.designated (codeVector S q) (S.law q) j) =
        .inl (.inr ⟨q,j⟩) := codeName_designated S q j
  simp only [Function.comp_apply, hcd] at hπ
  exact hπ.trans hc

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.actual_code_mean_eq
#print axioms HaltingLCS.LiteralTests.actual_pair_stability
