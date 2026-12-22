import NativeGridLiteralNumericGame
import Papers.LowTotalDegree.BCSHalting.BaseSpectral
import Papers.LowTotalDegree.BCSHalting.OutcomeRelabel
import GameEquivTransport

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition BaseSpectral
open SampledComparisonGame (Answer)
open scoped BigOperators
noncomputable section

/-- Arbitrary listed natural-name three-variable systems. Source
row indices and variable names are preserved, and dormant names do not
appear in any constraint. -/
def DistinctRows (L : List Row) : Prop :=
  ∀ i : Fin L.length, Function.Injective (fun s : Fin 3 => sendNumeric L (s,i))

structure NumericOperatorSolution (L : List Row) (d : ℕ) where
  u : Fin (bound L) → Matrix (Fin d) (Fin d) ℂ
  hermitian : ∀ v, (u v).IsHermitian
  square : ∀ v, u v * u v = 1
  commute : ∀ i s t, Commute (u (sendNumeric L (s,i))) (u (sendNumeric L (t,i)))
  parity : ∀ i, u (sendNumeric L (0,i)) * u (sendNumeric L (1,i)) *
    u (sendNumeric L (2,i)) = sign (L.get i).2.2.2 • 1

private def asBits (a : Fin 3 → Bool) : Answer := (a 0,a 1,a 2)

private theorem asBits_slot (a : Fin 3 → Bool) (s : Fin 3) :
    responseAtSlot (asBits a) s = a s := by fin_cases s <;> rfl

private theorem mul_signs (a : Fin 3 → Bool) :
    sign (a 2) * sign (a 1) * sign (a 0) = sign (parity3 (asBits a)) := by
  rcases h0 : a 0 with _|_ <;> rcases h1 : a 1 with _|_ <;>
    rcases h2 : a 2 with _|_ <;> norm_num [asBits, parity3, sign, h0, h1, h2]

theorem slotFin_send (L : List Row) (hw : DistinctRows L) (i : Fin L.length) (s : Fin 3) :
    slotFin (L.get i) (sendNumeric L (s,i)).val = s := by
  have h00 : (sendNumeric L (0,i)).val = (L.get i).1 := rfl
  have h11 : (sendNumeric L (1,i)).val = (L.get i).2.1 := rfl
  have h22 : (sendNumeric L (2,i)).val = (L.get i).2.2.1 := rfl
  have h01 : (L.get i).1 ≠ (L.get i).2.1 := by
    intro he
    have h' : sendNumeric L (0,i) = sendNumeric L (1,i) := Fin.ext (h00.trans (he.trans h11.symm))
    exact (by decide : (0 : Fin 3) ≠ 1) (hw i h')
  have h02 : (L.get i).1 ≠ (L.get i).2.2.1 := by
    intro he
    have h' : sendNumeric L (0,i) = sendNumeric L (2,i) := Fin.ext (h00.trans (he.trans h22.symm))
    exact (by decide : (0 : Fin 3) ≠ 2) (hw i h')
  have h12 : (L.get i).2.1 ≠ (L.get i).2.2.1 := by
    intro he
    have h' : sendNumeric L (1,i) = sendNumeric L (2,i) := Fin.ext (h11.trans (he.trans h22.symm))
    exact (by decide : (1 : Fin 3) ≠ 2) (hw i h')
  apply Fin.ext
  fin_cases s
  · change (slotFin (L.get i) (sendNumeric L (0,i)).val).val = 0
    rw [h00]
    simp only [slotFin,slot,ite_true]
  · change (slotFin (L.get i) (sendNumeric L (1,i)).val).val = 1
    rw [h11]
    simp only [slotFin,slot,ite_eq_right h01,ite_true]
  · change (slotFin (L.get i) (sendNumeric L (2,i)).val).val = 2
    rw [h22]
    simp only [slotFin,slot,ite_eq_right h02,ite_eq_right h12]

variable {L : List Row} {d : ℕ} (S : NumericOperatorSolution L d)

private def R (i : Fin L.length) (s : Fin 3) := S.u (sendNumeric L (s,i))

private def spectralRow (i : Fin L.length) : POVM (Fin 3 → Bool) (Fin d) :=
  jointPOVM (R S i) (S.commute i) (fun s => (S.hermitian _).eq) (fun s => S.square _)

include S in
theorem operator_rawPerfect (hL : 0 < L.length) (hD : DistinctRows L) (hd : 0 < d) :
    ∃ T : Strategy (rawGame L hL), T.winProbability = 1 := by
  classical
  apply PerfectIncidence.exists_perfect_of_transposed_rows hd (rawGame L hL)
    (fun i => OutcomeRelabel.pushPOVM (spectralRow S i) asBits)
    (fun v => bitPOVM (S.u v) (S.hermitian v).eq (S.square v))
  intro i v a b hw hb
  obtain ⟨s,hs⟩ : ∃ s, sendNumeric L (s,i) = v := by
    by_contra hn
    simp only [rawGame, SampledComparisonGame.game, SampledComparisonGame.pushedWeight] at hw
    have hh (z : Fin 3 × Fin L.length) : ¬ (z.2 = i ∧ sendNumeric L z = v) := by
      rcases z with ⟨s,j⟩
      rintro ⟨hz,h⟩
      change j = i at hz
      subst j
      exact hn ⟨s,h⟩
    simp [hh] at hw
  subst v
  change decide (parity3 a = (L.get i).2.2.2 ∧ responseAtSlot a
    (slotFin (L.get i) (sendNumeric L (s,i)).val) = b) = false at hb
  rw [slotFin_send L hD i s] at hb
  simp only [OutcomeRelabel.pushPOVM,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro c hc
  simp only [Finset.mem_filter] at hc
  have ha := hc.2
  subst a
  have eig (t : Fin 3) : R S i t * (spectralRow S i).effect c =
      sign (c t) • (spectralRow S i).effect c :=
    jointOn_eigen _ _ _ _ (fun s => S.square (sendNumeric L (s,i))) (Finset.mem_univ t)
  by_cases hp : parity3 (asBits c) = (L.get i).2.2.2
  · simp only [hp,eq_self,true_and,asBits_slot,decide_eq_false_iff_not] at hb
    apply PerfectIncidence.mul_eq_zero_of_eigenvalue_ne _ _ (S.u (sendNumeric L (s,i)))
      (sign_ne (Ne.symm hb))
    · exact bitEffect_eigen_right _ (S.square _) _
    · exact eig s
  · have he : R S i 0 * R S i 1 * R S i 2 = sign (L.get i).2.2.2 • 1 := S.parity i
    have eq := congrArg (fun M => M * (spectralRow S i).effect c) he
    simp only [Matrix.mul_assoc,eig,Matrix.mul_smul,smul_smul,smul_mul_assoc,one_mul,mul_signs] at eq
    have hn := sub_ne_zero.mpr (sign_ne hp)
    have hz : (sign (parity3 (asBits c)) - sign (L.get i).2.2.2) •
      (spectralRow S i).effect c = 0 := by rw [sub_smul,eq,sub_self]
    rw [(smul_eq_zero.mp hz).resolve_left hn,mul_zero]

include S in
theorem operator_numericPerfect (hL : 0 < L.length) (hD : DistinctRows L) (hd : 0 < d) :
    ∃ T : Strategy (numericGame L hL), T.winProbability = 1 := by
  obtain ⟨T,hT⟩ := operator_rawPerfect S hL hD hd
  refine ⟨HaltingLCS.GameEquivTransport.pull _ T (Equiv.refl _) (Equiv.refl _)
    answerEquiv boolEquiv, ?_⟩
  exact (HaltingLCS.GameEquivTransport.pull_score (Equiv.refl _) (Equiv.refl _)
    answerEquiv boolEquiv (fun _ _ => rfl) (fun _ _ _ _ => rfl) T).trans hT

end
end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.operator_numericPerfect
