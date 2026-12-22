import WeightedRowCopy
import Papers.LowTotalDegree.BCSHalting.BaseStrategyApproximationOrdered

/-! Exact weighted Schmidt mismatch moments from the accepted outcome
of the three-slot base game in Halting-LCS, §9.1 Step 4. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

namespace HaltingLCS.WeightedSchmidt

open Finset Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSchmidtMismatch WeightedRowCopy

noncomputable section

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (D : Layout X V)

abbrev TripleSlots := ∀ x : X, Fin 3 ≃ {j // j ∈ D.support x}

theorem slots_card (L : TripleSlots D) (x : X) : (D.support x).card = 3 := by
  simpa using (Fintype.card_congr (L x)).symm

def tripleSlotsOfCard (h : ∀ x, (D.support x).card = 3) : TripleSlots D :=
  fun x => Fintype.equivOfCardEq (by simp [h x])

abbrev nameAt (L : TripleSlots D) (x : X) (j : Fin 3) := (L x j).val

theorem sum_slots (L : TripleSlots D) {R : Type} [AddCommMonoid R] (x : X) (f : V → R) :
    (∑ j ∈ D.support x, f j) = ∑ j : Fin 3, f (nameAt D L x j) := by
  rw [Finset.sum_subtype (D.support x) (fun _ => Iff.rfl) f]
  exact (Fintype.sum_equiv (L x) (fun j : Fin 3 => f (nameAt D L x j)) (fun j => f j.val)
    (fun _ => rfl)).symm

variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1)

abbrev WG := weighted D p hp hpn

theorem exists_legal_projective (S : Strategy (WG D p hp hpn)) :
    ∃ T : Strategy (WG D p hp hpn), GameDilation.IsProjective T ∧
      (∀ x a, ¬ legal D x a → (T.aliceMeasurement x).effect a = 0) ∧
      S.winProbability ≤ T.winProbability := by
  apply ProjectiveLegalRows.exists_legal_projective_win_ge S (fun _ => false) false
    (legal D) (BaseStrategyRows.repair D) (BaseStrategyRows.repair_legal D)
  intro x j a b _ h
  change accept D x j a b = true at h
  change accept D x j (BaseStrategyRows.repair D x a) b = true
  have hl : legal D x a := (of_decide_eq_true h).2.1
  simpa only [BaseStrategyRows.repair, ite_eq_left hl] using h

theorem weighted_loss_slots (L : TripleSlots D) (S : Strategy (WG D p hp hpn)) :
    (∑ x, p x * ∑ j : Fin 3, reject S x (nameAt D L x j)) =
      3 * (1 - S.winProbability) := by
  rw [loss_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sum_slots D L]
  have hw (j : V) : (WG D p hp hpn).questionWeight x j =
      if j ∈ D.support x then p x * (3 : ℝ)⁻¹ else 0 := by
    by_cases h : j ∈ D.support x <;> simp [weighted, slot, h, slots_card D L x]
  simp only [hw, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [show (univ.filter fun j => j ∈ D.support x) = D.support x by ext; simp]
  simp only [← Finset.mul_sum]
  ring

variable {m : ℕ} (lam : Fin m → ℝ) (P : X → POVM (V → Bool) (Fin m))
  (Q : V → POVM Bool (Fin m)) (hn : ‖diagonalSchmidtState lam‖ = 1)

abbrev US := BaseStrategyApproximationOrdered.pureS D lam P Q hn
abbrev DS := pureVectorStrategy (WG D p hp hpn) (diagonalSchmidtState lam) hn P Q

def error (x : X) (j : V) : ℝ :=
  let B : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.bobObs D (US D lam P Q hn) j
  let A : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.aliceObs D (US D lam P Q hn) x j
  ‖B * weight lam - weight lam * A.transpose‖

theorem error_nonneg (x : X) (j : V) : 0 ≤ error D lam P Q hn x j := norm_nonneg _

theorem rejected_eq_mismatched (hLegal : ∀ x a, ¬ legal D x a → (P x).effect a = 0)
    (x : X) (j : V) (hj : j ∈ D.support x) :
    reject (DS D p hp hpn lam P Q hn) x j =
      BaseStrategyRows.mismatched D (US D lam P Q hn) x j := by
  unfold reject BaseStrategyRows.mismatched
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : legal D x a
  · have ha : (WG D p hp hpn).predicate x j a b = true ↔ a j = b := by
      change accept D x j a b = true ↔ _
      simp [accept, hj, h]
    rw [if_congr ha rfl rfl]
    rfl
  · have hzeroW : (DS D p hp hpn lam P Q hn).outcomeProbability x j a b = 0 := by
      unfold Strategy.outcomeProbability Strategy.jointEffect
      let R : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ := (DS D p hp hpn lam P Q hn).state.matrix
      change (Matrix.trace (R * ((P x).effect a ⊗ₖ (Q j).effect b))).re = 0
      rw [hLegal x a h, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hzeroU : (US D lam P Q hn).outcomeProbability x j a b = 0 := hzeroW
    simp only [hzeroW, hzeroU, ite_self]

theorem error_sq_eq_rejected (hProj : GameDilation.IsProjective (US D lam P Q hn))
    (hLegal : ∀ x a, ¬ legal D x a → (P x).effect a = 0)
    (x : X) (j : V) (hj : j ∈ D.support x) :
    error D lam P Q hn x j ^ 2 = 4 * reject (DS D p hp hpn lam P Q hn) x j := by
  rw [rejected_eq_mismatched D p hp hpn lam P Q hn hLegal x j hj]
  exact weighted_mismatch D P Q lam hn hProj.1 hProj.2 x j

theorem second_moment (L : TripleSlots D) (hProj : GameDilation.IsProjective (US D lam P Q hn))
    (hLegal : ∀ x a, ¬ legal D x a → (P x).effect a = 0) :
    (∑ x, p x * ∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j) ^ 2) =
      12 * (1 - (DS D p hp hpn lam P Q hn).winProbability) := by
  have he (x : X) (j : Fin 3) :=
    error_sq_eq_rejected D p hp hpn lam P Q hn hProj hLegal x (nameAt D L x j) (L x j).property
  simp_rw [he, ← Finset.mul_sum, mul_left_comm (p _) 4, ← Finset.mul_sum]
  rw [weighted_loss_slots D p hp hpn L]
  ring

include hp hpn in
/-- Weighted Cauchy–Schwarz costs only the three slots. -/
theorem first_moment_of_second (e : X → Fin 3 → ℝ) (hne : ∀ x j, 0 ≤ e x j)
    {η : ℝ} (hη : 0 ≤ η) (h₂ : (∑ x, p x * ∑ j, e x j ^ 2) ≤ 12 * η) :
    (∑ x, p x * ∑ j, e x j) ≤ 6 * Real.sqrt η := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (X × Fin 3))
    (fun z => Real.sqrt (p z.1)) (fun z => Real.sqrt (p z.1) * e z.1 z.2)
  have h₁A (z : X × Fin 3) : Real.sqrt (p z.1) * (Real.sqrt (p z.1) * e z.1 z.2) =
      p z.1 * e z.1 z.2 := by rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hp z.1)]
  have h₂A (z : X × Fin 3) : (Real.sqrt (p z.1) * e z.1 z.2) ^ 2 =
      p z.1 * e z.1 z.2 ^ 2 := by rw [mul_pow, Real.sq_sqrt (hp z.1)]
  simp_rw [h₁A, h₂A, Real.sq_sqrt (hp _), Fintype.sum_prod_type, ← Finset.mul_sum] at h
  have hsum : (∑ x : X, ∑ _ : Fin 3, p x) = 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum, hpn, mul_one]
  rw [hsum] at h
  apply (sq_le_sq₀ (Finset.sum_nonneg fun x _ => mul_nonneg (hp x)
    (Finset.sum_nonneg fun j _ => hne x j)) (by positivity : 0 ≤ 6 * Real.sqrt η)).mp
  rw [mul_pow, Real.sq_sqrt hη]
  linarith only [h, h₂]

/-- Legalize and put the strategy in a common Schmidt basis. The moments
are bounded by the loss of the original strategy before repair. -/
theorem diagonal_moments (L : TripleSlots D) (S : Strategy (WG D p hp hpn)) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (hn : ‖diagonalSchmidtState lam‖ = 1)
      (P : X → POVM (V → Bool) (Fin m)) (Q : V → POVM Bool (Fin m)),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i ^ 2 = 1) ∧
      GameDilation.IsProjective (US D lam P Q hn) ∧
      (∀ x a, ¬ legal D x a → (P x).effect a = 0) ∧
      S.winProbability ≤ (DS D p hp hpn lam P Q hn).winProbability ∧
      (∑ x, p x * ∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j)) ≤
        6 * Real.sqrt (1 - S.winProbability) ∧
      (∑ x, p x * ∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j) ^ 2) ≤
        12 * (1 - S.winProbability) := by
  obtain ⟨T, hP, hLegal, hwin⟩ := exists_legal_projective D p hp hpn S
  obtain ⟨m, lam, hn, P, Q, hLam, hProj, hLegal', hOut⟩ :=
    BaseSchmidtPreparation.strategy_diagonal_form T hP (legal D)
      (BaseStrategyRows.defaultAnswer D) (fun _ => false) (BaseStrategyRows.defaultAnswer_legal D)
      hLegal
  have hWin : (DS D p hp hpn lam P Q hn).winProbability = T.winProbability := by
    simp only [Strategy.winProbability, hOut]
  have hP' : GameDilation.IsProjective (US D lam P Q hn) := ⟨hProj.1, hProj.2⟩
  have hsum : ∑ i, lam i ^ 2 = 1 := by rw [← diagonalSchmidtState_norm_sq, hn, one_pow]
  have h2 := second_moment D p hp hpn lam P Q hn L hP' hLegal'
  rw [hWin] at h2
  have h2' : (∑ x, p x * ∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j) ^ 2) ≤
      12 * (1 - S.winProbability) := by linarith only [h2, hwin]
  refine ⟨m, lam, hn, P, Q, hLam, hsum, hP', hLegal', hWin.symm ▸ hwin, ?_, h2'⟩
  exact first_moment_of_second p hp hpn _ (fun x j => error_nonneg D lam P Q hn x _)
    (sub_nonneg.mpr S.winProbability_le_one) h2'

end

end HaltingLCS.WeightedSchmidt
