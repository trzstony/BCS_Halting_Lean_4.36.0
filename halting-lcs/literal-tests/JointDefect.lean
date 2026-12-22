import JointPresentation

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators

namespace HaltingLCS.LiteralTests

noncomputable section

variable {S V : Type} [Fintype S]

local instance finiteImage (f : S → V) : Fintype (Set.range f) := Fintype.ofFinite _

/-- Aggregating equal relators does not change any real weighted defect. -/
theorem supportedWeight_real_transport (f : S → V) (μ : S → ℚ) (c : V → ℝ) :
    ∑ x : Set.range f, (supportedWeight f μ x : ℝ) * c x.val =
      ∑ s, (μ s : ℝ) * c (f s) := by
  classical
  unfold supportedWeight
  simp only [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have he (x : Set.range f) : ((if f s = x.val then μ s else 0 : ℚ) : ℝ) * c x.val =
      if (⟨f s, s, rfl⟩ : Set.range f) = x then (μ s : ℝ) * c (f s) else 0 := by
    by_cases h : f s = x.val
    · simp only [ite_eq_left h, Subtype.ext_iff]
      rw [← h]
    · simp [h, Subtype.ext_iff]
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NormalizedTiling

variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable (c : Word (JointName (ExactRegistry T r hr mark)) → ℝ)

theorem actual_mean_defect :
    ∑ x : Set.range (actualJointWord T r hr mark),
      (presentationWeight T r hr mark x : ℝ) * c x.val =
    (∑ a : ExactTicket T r hr mark,
      (ticketWeight T r hr mark a : ℝ) * c (actualJointWord T r hr mark a)) :=
  supportedWeight_real_transport _ _ c

theorem actual_per_pair_code_defect_le (hc : ∀ w, 0 ≤ c w) (q : Root r hr) :
    (∑ a : CodeWord (ExactRegistry T r hr mark) q,
      (additiveTicketWeight T r hr mark q a : ℝ) *
        c (actualJointWord T r hr mark (.inr ⟨q,a⟩))) ≤
    (2 * Fintype.card (Root r hr) : ℝ) *
      ∑ x : Set.range (actualJointWord T r hr mark),
        (presentationWeight T r hr mark x : ℝ) * c x.val := by
  rw [actual_mean_defect]
  exact additive_pair_le_joined
    (L := ActualSeed T r hr) (P := Root r hr) (C := fun p => ↥(CodeWord (ExactRegistry T r hr mark) p))
    (seedWeight r hr _ _ _) (additiveTicketWeight T r hr mark)
    (fun a => (seedWeight_pos r hr _ _ _ a).le)
    (fun p w => (additiveTicketWeight_pos T r hr mark p w).le)
    (fun a => c (actualJointWord T r hr mark a)) (fun _ => hc _) q

theorem actual_five_defect_le (hc : ∀ w, 0 ≤ c w) :
    (∑ a : ActualSeed T r hr, (seedWeight r hr _ _ _ a : ℝ) *
      c (actualJointWord T r hr mark (.inl a))) ≤
    2 * ∑ x : Set.range (actualJointWord T r hr mark),
      (presentationWeight T r hr mark x : ℝ) * c x.val := by
  rw [actual_mean_defect]
  change _ ≤ 2 * ∑ a, (joinedWeight (seedWeight r hr _ _ _)
    (additiveTicketWeight T r hr mark) a : ℝ) * c (actualJointWord T r hr mark a)
  rw [joined_mean_eq]
  have hn : 0 ≤ (∑ p : Root r hr, ∑ a,
    (additiveTicketWeight T r hr mark p a : ℝ) *
      c (actualJointWord T r hr mark (.inr ⟨p,a⟩))) /
    (2 * Fintype.card (Root r hr)) := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by exact_mod_cast (additiveTicketWeight_pos T r hr mark p a).le) (hc _)
  linarith only [hn]


end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.supportedWeight_real_transport
#print axioms HaltingLCS.LiteralTests.actual_mean_defect
#print axioms HaltingLCS.LiteralTests.actual_per_pair_code_defect_le
#print axioms HaltingLCS.LiteralTests.actual_five_defect_le
