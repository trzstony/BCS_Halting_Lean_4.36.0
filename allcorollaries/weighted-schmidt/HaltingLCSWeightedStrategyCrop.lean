import HaltingLCSWeightedLocalRelators
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedRounding

/-! From the actual weighted game strategy through the common spectral
cut to the mean normalized defects of the four exact row relators. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace HaltingLCS.WeightedSchmidt

open Finset Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseRowOrder BaseSchmidtMismatch BaseRestrictionGap HaltingConjugacyWords
open BaseWeightedRelators HaltingLCSWeightedRounding SlofstraSixRows

noncomputable section

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (D : Layout X V) (L : TripleSlots D)

theorem nameAt_injective (x : X) : Function.Injective (nameAt D L x) :=
  fun _ _ h => (L x).injective (Subtype.ext h)

/-- Row products use the same literal slot order as the rounding words. -/
def orderOfSlots : Order D where
  letters x := [nameAt D L x 0, nameAt D L x 1, nameAt D L x 2]
  nodup x := by
    have hi := nameAt_injective D L x
    have h01 : nameAt D L x 0 ≠ nameAt D L x 1 := hi.ne (by decide)
    have h02 : nameAt D L x 0 ≠ nameAt D L x 2 := hi.ne (by decide)
    have h12 : nameAt D L x 1 ≠ nameAt D L x 2 := hi.ne (by decide)
    simp [h01, h02, h12]
  toFinset_eq x := by
    ext j
    rw [List.mem_toFinset]
    constructor
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      all_goals exact (L x _).property
    · intro h
      obtain ⟨s, hs⟩ := (L x).surjective ⟨j, h⟩
      have hv : nameAt D L x s = j := congrArg Subtype.val hs
      rw [← hv]
      fin_cases s <;> simp

@[simp] theorem orderOfSlots_letters (x : X) :
    (orderOfSlots D L).letters x = [nameAt D L x 0, nameAt D L x 1, nameAt D L x 2] := rfl

variable {m : ℕ} (lam : Fin m → ℝ) (P : X → POVM (V → Bool) (Fin m))
  (Q : V → POVM Bool (Fin m)) (hn : ‖diagonalSchmidtState lam‖ = 1)
variable (hP : GameDilation.IsProjective (US D lam P Q hn))

/-- Literal equality of the two row-relator conventions. The sign is
inserted exactly on the product only; inverse letters in the three
commutators can be plain letters because Bob's operators square to 1. -/
theorem fourRelators_eq_relatorError (x : X) (r : Fin 4) :
    fourRelators D lam P Q hn hP (orderOfSlots D L) L x r =
      relatorError (bobUnit D lam P Q hn hP) (nameAt D L x) (D.rhs x) r := by
  have hinv (j : V) :
      (bobUnit D lam P Q hn hP j)⁻¹ = bobUnit D lam P Q hn hP j :=
    inv_eq_of_mul_eq_one_right (bob_sq D lam P Q hn hP j)
  refine Fin.cases ?_ (fun q => ?_) r
  · simp [fourRelators, relatorError, rowRelator, rowSign, rowWord]
  · simp only [fourRelators, Fin.cases_succ]
    fin_cases q <;>
      simp [relatorError, rowRelator, rowSign, rowWord, slotPair, Fin.succ,
        signedUnitary, hinv, eval_cons, eval_nil, mul_assoc]

theorem bob_hermitian (j : V) :
    (bobUnit D lam P Q hn hP j : Matrix (Fin m) (Fin m) ℂ)ᴴ =
      (bobUnit D lam P Q hn hP j : Matrix (Fin m) (Fin m) ℂ) :=
  (BaseStrategyRows.bobObs_selfAdjoint D (US D lam P Q hn) j).eq

variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1)

/-- Actual strategies yield one nonzero common crop and one unitary
reflection per original variable. The law is the given row law. -/
theorem weighted_strategy_crop (T : Strategy (WG D p hp hpn)) :
    ∃ (m : ℕ) (S : Finset (Fin m)) (Z : V → U S),
      S.Nonempty ∧ (∀ j, Z j * Z j = 1) ∧
      (∀ j, (Z j : Matrix S S ℂ)ᴴ = (Z j : Matrix S S ℂ)) ∧
      (∑ i, p i * ∑ r : Fin 4,
        hsDistance (rowRelator Z (nameAt D L i) (D.rhs i) r) 1 ^ 2) ≤
        25 * (768 + 12 * Real.sqrt 2) * Real.sqrt (1 - T.winProbability) := by
  obtain ⟨m, lam, hn, P, Q, hLam, hnorm, hP, hLegal, _hWin, hFirst, hSecond⟩ :=
    diagonal_moments D p hp hpn L T
  let B := bobUnit D lam P Q hn hP
  let e i j := error D lam P Q hn i (nameAt D L i j)
  let η := 1 - T.winProbability
  have hRel (i : X) (r : Fin 4) :
      ‖relatorError B (nameAt D L i) (D.rhs i) r * weight lam‖ ^ 2 ≤
        16 * ∑ j, e i j ^ 2 := by
    rw [← fourRelators_eq_relatorError D L lam P Q hn hP i r]
    exact local_relator_sq D lam P Q hn hP (orderOfSlots D L) L hLegal i r
  have hComm (i : X) (j : Fin 3) :
      ‖(B (nameAt D L i j) : Matrix (Fin m) (Fin m) ℂ) * weight lam -
        weight lam * B (nameAt D L i j)‖ ≤ Real.sqrt 2 * e i j :=
    local_commutator D lam P Q hn hP hLam i (nameAt D L i j)
  obtain ⟨S, hS, hEnergy⟩ := HaltingLCSWeightedCut.select_row_budget p hp
    (fun i j => B (nameAt D L i j)) (fun i r => relatorError B (nameAt D L i) (D.rhs i) r)
    e lam hLam hnorm η hFirst hSecond hRel hComm
  obtain ⟨Z, hZ, hRound⟩ := rounded_row_budget p hp B
    (bob_hermitian D lam P Q hn hP) (nameAt D L) D.rhs S hS
    (768 * η + 12 * Real.sqrt (2 * η)) hEnergy
  have hzHerm (j : V) : (Z j : Matrix S S ℂ)ᴴ = (Z j : Matrix S S ℂ) := by
    let A : Matrix S S ℂ := Z j
    have hA : A * A = 1 := congrArg Subtype.val (hZ j)
    have hCA : Aᴴ * A = 1 := Unitary.coe_star_mul_self (Z j)
    calc
      Aᴴ = Aᴴ * 1 := (mul_one _).symm
      _ = Aᴴ * (A * A) := by rw [hA]
      _ = A := by rw [← mul_assoc, hCA, one_mul]
  have hη₀ : 0 ≤ η := sub_nonneg.mpr T.winProbability_le_one
  have hη₁ : η ≤ 1 := by dsimp [η]; linarith only [T.winProbability_nonneg]
  have hηs : η ≤ Real.sqrt η := by
    apply (sq_le_sq₀ hη₀ (Real.sqrt_nonneg η)).mp
    rw [Real.sq_sqrt hη₀]
    nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁)]
  refine ⟨m, S, Z, hS, hZ, hzHerm, hRound.trans ?_⟩
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hηs]

end

end HaltingLCS.WeightedSchmidt
