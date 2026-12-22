import NativeIncidencePullback
import Papers.LowTotalDegree.BCSHalting.RationalUniformRows

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeBinaryComparison
noncomputable section
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open ThreeVariableVerifierCore RationalVerifierCode SampledComparisonGame
open scoped BigOperators
variable {J V : Type} [Fintype J] [Fintype V]

/-- Alice observes the actual occurrence, even when two rows coincide. -/
def occurrenceGame (row : J → Equation V) (w : Fin 3 × J → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : Game J V Answer Bool where
  questionWeight := pushedWeight w Prod.snd (fun i => (row i.2).1 i.1)
  weight_nonneg _ _ := Finset.sum_nonneg fun i _ => by split <;> first | exact hn i | exact le_rfl
  weight_normalized := by
    simpa [ht] using sum_pushedWeight w Prod.snd (fun i => (row i.2).1 i.1) (fun _ _ => 1)
  predicate j v a b := accept (row j) v a b

def rationalOccurrence (C : Code J V) : Game J V Answer Bool :=
  occurrenceGame C.row (fun i => (slotMass C (i.2,i.1) : ℝ))
    (fun i => by exact_mod_cast div_nonneg (C.nonneg i.2) (by norm_num : 0 ≤ (3 : ℚ))) (by
      have h : (∑ a, (slotMass C a : ℝ)) = 1 := by exact_mod_cast slotMass_normalized C
      rw [← h]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl))

/-- The ticket is visible, as required for literal uniform row-occurrence play. -/
def ticketOccurrence (C : Code J V) : Game (Ticket C) V Answer Bool :=
  occurrenceGame (fun t => C.row t.1) (fun _ => 1 / ((commonDen C : ℝ) * 3))
    (fun _ => by positivity) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        ticket_card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hd : (commonDen C : ℝ) ≠ 0 := by exact_mod_cast (commonDen_pos C).ne'
      field_simp [hd])

def localScore {G : Game J V Answer Bool} (row : J → Equation V) (S : Strategy G) (j : J) : ℝ :=
  (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ a : Answer, ∑ b : Bool,
    if accept (row j) ((row j).1 i) a b = true
    then S.outcomeProbability j ((row j).1 i) a b else 0

theorem occurrence_score (row : J → Equation V) (w : J → ℝ)
    (hn : ∀ i : Fin 3 × J, 0 ≤ w i.2 / 3) (ht : ∑ i : Fin 3 × J, w i.2 / 3 = 1)
    (S : Strategy (occurrenceGame row (fun i => w i.2 / 3) hn ht)) :
    S.winProbability = ∑ j, w j * localScore row S j := by
  unfold Strategy.winProbability occurrenceGame
  rw [sum_pushedWeight, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold localScore
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rational_score (C : Code J V) (S : Strategy (rationalOccurrence C)) :
    S.winProbability = ∑ j, (C.mass j : ℝ) * localScore C.row S j := by
  unfold Strategy.winProbability
  change ∑ x, ∑ y, pushedWeight (fun i : Fin 3 × J => (slotMass C (i.2,i.1) : ℝ))
      Prod.snd (fun i => (C.row i.2).1 i.1) x y * _ = _
  rw [sum_pushedWeight, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold localScore
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [slotMass, Rat.cast_div, Rat.cast_ofNat, rationalOccurrence, occurrenceGame]
  ring

theorem ticket_score (C : Code J V) (S : Strategy (ticketOccurrence C)) :
    S.winProbability = ∑ t, (commonDen C : ℝ)⁻¹ * localScore (fun t => C.row t.1) S t := by
  unfold Strategy.winProbability
  change ∑ x, ∑ y, pushedWeight (fun _ : Fin 3 × Ticket C => 1 / ((commonDen C : ℝ) * 3))
      Prod.snd (fun i => (C.row i.2.1).1 i.1) x y * _ = _
  rw [sum_pushedWeight, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold localScore
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ticketOccurrence, occurrenceGame]
  simp only [one_div, mul_inv]
  rfl

theorem ticket_le (C : Code J V) :
    entangledValue (ticketOccurrence C) ≤ entangledValue (rationalOccurrence C) := by
  classical
  have hd : 0 < (commonDen C : ℝ) := by exact_mod_cast commonDen_pos C
  have hcard : Nonempty (Ticket C) := Fintype.card_pos_iff.mp (by rw [ticket_card]; exact commonDen_pos C)
  by_cases hs : (Set.range (Strategy.winProbability (G := ticketOccurrence C))).Nonempty
  · change sSup _ ≤ _
    apply csSup_le hs
    rintro _ ⟨S,rfl⟩
    let sc (j : J) (i : Fin (multiplicity C j)) :=
      localScore (fun t => C.row t.1) S ⟨j,i⟩
    have hbest (j : J) (hj : 0 < multiplicity C j) :
        ∃ i : Fin (multiplicity C j), ∀ z, sc j z ≤ sc j i := by
      let _ : Nonempty (Fin (multiplicity C j)) := ⟨⟨0,hj⟩⟩
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (sc j) Finset.univ_nonempty
      exact ⟨i,fun z => hi z (Finset.mem_univ z)⟩
    let best (j : J) : Ticket C :=
      if hj : 0 < multiplicity C j then ⟨j,Classical.choose (hbest j hj)⟩
      else Classical.choice hcard
    let T := IncidencePullback.pull (rationalOccurrence C) S best id
    have hwin : S.winProbability ≤ T.winProbability := by
      rw [ticket_score, rational_score, Fintype.sum_sigma]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : 0 < multiplicity C j
      · have hbestScore : localScore C.row T j = sc j (Classical.choose (hbest j hj)) := by
          simp only [localScore, T, IncidencePullback.pull, best, dite_eq_left hj,
            sc, Strategy.outcomeProbability, Strategy.jointEffect]
          rfl
        rw [hbestScore, ← Finset.mul_sum]
        have hu := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (multiplicity C j))))
          (fun i _ => Classical.choose_spec (hbest j hj) i)
        have he : (multiplicity C j : ℝ) = (commonDen C : ℝ) * C.mass j := by
          exact_mod_cast multiplicity_cast C j
        have hz : (commonDen C : ℝ)⁻¹ * (multiplicity C j : ℝ) = C.mass j := by
          rw [he, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
        exact (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hd.le)).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hz])
      · have hz : multiplicity C j = 0 := by omega
        have hm : (C.mass j : ℝ) = 0 := by
          have he : (multiplicity C j : ℝ) = (commonDen C : ℝ) * C.mass j := by
            exact_mod_cast multiplicity_cast C j
          rw [hz, Nat.cast_zero] at he
          rcases mul_eq_zero.mp he.symm with h | h
          · exact (hd.ne' h).elim
          · exact h
        simp [hz, hm]
    exact hwin.trans (le_csSup (winProbabilities_bddAbove _) ⟨T,rfl⟩)
  · unfold entangledValue at ⊢
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    exact entangledValue_nonneg _

end
end HaltingLCS.NativeBinaryComparison
#print axioms HaltingLCS.NativeBinaryComparison.ticket_le
