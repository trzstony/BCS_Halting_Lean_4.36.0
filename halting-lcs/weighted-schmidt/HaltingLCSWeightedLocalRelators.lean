import HaltingLCSWeightedSchmidt

/-! The four actual row relators and three actual commutators required by
the manuscript's weighted common cut. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace HaltingLCS.WeightedSchmidt

open Finset Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSchmidtMismatch BaseSchmidtCommutator BaseWeightedRelators
open BaseRestrictionGap BaseRowOrder BaseStrategyApproximationOrdered SlofstraSixRows HaltingConjugacyWords

noncomputable section

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (D : Layout X V)
variable {m : ℕ} (lam : Fin m → ℝ) (P : X → POVM (V → Bool) (Fin m))
  (Q : V → POVM Bool (Fin m)) (hn : ‖diagonalSchmidtState lam‖ = 1)
variable (hP : GameDilation.IsProjective (US D lam P Q hn))

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

def bobUnit (j : V) : U (Fin m) :=
  asUnitary (BaseStrategyRows.bobObs D (US D lam P Q hn) j)
    (BaseStrategyRows.bobObs_selfAdjoint D (US D lam P Q hn) j)
    (BaseStrategyRows.bobObs_involutive D (US D lam P Q hn) hP j)

abbrev aliceUnit (x : X) : V → U (Fin m) := alice D lam P Q hn hP x

theorem bob_sq (j : V) : bobUnit D lam P Q hn hP j * bobUnit D lam P Q hn hP j = 1 := by
  apply Subtype.ext
  exact BaseStrategyRows.bobObs_involutive D (US D lam P Q hn) hP j

theorem alice_sq (x : X) (j : V) :
    aliceUnit D lam P Q hn hP x j * aliceUnit D lam P Q hn hP x j = 1 := by
  apply Subtype.ext
  let A : Mat := BaseStrategyRows.aliceObs D (US D lam P Q hn) x j
  change A.transpose * A.transpose = 1
  rw [← Matrix.transpose_mul]
  exact (congrArg Matrix.transpose
    (BaseStrategyRows.aliceObs_involutive D (US D lam P Q hn) hP x j)).trans Matrix.transpose_one

theorem alice_comm (x : X) (j k : V) :
    Commute (aliceUnit D lam P Q hn hP x j) (aliceUnit D lam P Q hn hP x k) := by
  apply Subtype.ext
  let A : V → Mat := BaseStrategyRows.aliceObs D (US D lam P Q hn) x
  change (A j).transpose * (A k).transpose = (A k).transpose * (A j).transpose
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul,
    (BaseStrategyRows.aliceObs_commute D (US D lam P Q hn) hP x k j).eq]

theorem error_unit (x : X) (j : V) :
    ‖(bobUnit D lam P Q hn hP j : Mat) * weight lam -
      weight lam * (aliceUnit D lam P Q hn hP x j : Mat)‖ = error D lam P Q hn x j := rfl

theorem local_commutator (hLam : ∀ i, 0 ≤ lam i) (x : X) (j : V) :
    ‖(bobUnit D lam P Q hn hP j : Mat) * weight lam -
      weight lam * (bobUnit D lam P Q hn hP j : Mat)‖ ≤
      Real.sqrt 2 * error D lam P Q hn x j :=
  schmidt_commutator_le _ _
    (BaseStrategyRows.bobObs_selfAdjoint D (US D lam P Q hn) j)
    (BaseStrategyRows.aliceObs_selfAdjoint D (US D lam P Q hn) x j).transpose lam hLam

def radius (L : TripleSlots D) (x : X) : ℝ :=
  Real.sqrt (∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j) ^ 2)

theorem radius_sq (L : TripleSlots D) (x : X) :
    radius D lam P Q hn L x ^ 2 = ∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem error_le_radius (L : TripleSlots D) (x : X) (j : V) (hj : j ∈ D.support x) :
    error D lam P Q hn x j ≤ radius D lam P Q hn L x := by
  obtain ⟨k, hk⟩ := (L x).surjective ⟨j, hj⟩
  have hname : nameAt D L x k = j := congrArg Subtype.val hk
  apply (sq_le_sq₀ (error_nonneg D lam P Q hn x j) (show 0 ≤ radius D lam P Q hn L x from Real.sqrt_nonneg _)).mp
  rw [radius_sq, ← hname]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (error D lam P Q hn x (nameAt D L x k)))
    (mem_univ k)

abbrev slotPair : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)]

/-- The signed product word and the three oriented pair commutators. -/
def fourRelators (O : Order D) (L : TripleSlots D) (x : X) : Fin 4 → Mat :=
  let B := bobUnit D lam P Q hn hP
  Fin.cases
    (((eval B (O.letters x) * signedUnitary (Fin m) (D.rhs x) : U (Fin m)) : Mat) - 1)
    (fun q =>
      let i := nameAt D L x (slotPair q).1
      let j := nameAt D L x (slotPair q).2
      (((B i * B j * (B i)⁻¹ * (B j)⁻¹ : U (Fin m)) : Mat) - 1))

theorem local_relator_sq (O : Order D) (L : TripleSlots D)
    (hLegal : ∀ x a, ¬ legal D x a → (P x).effect a = 0) (x : X) (r : Fin 4) :
    ‖fourRelators D lam P Q hn hP O L x r * weight lam‖ ^ 2 ≤
      16 * ∑ j : Fin 3, error D lam P Q hn x (nameAt D L x j) ^ 2 := by
  let u := radius D lam P Q hn L x
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hh (j : V) (hj : j ∈ D.support x) :
      ‖(bobUnit D lam P Q hn hP j : Mat) * weight lam -
        weight lam * (aliceUnit D lam P Q hn hP x j : Mat)‖ ≤ u :=
    (error_unit D lam P Q hn hP x j).trans_le (error_le_radius D lam P Q hn L x j hj)
  have hl : ‖fourRelators D lam P Q hn hP O L x r * weight lam‖ ≤ 4 * u := by
    refine Fin.cases ?_ (fun q => ?_) r
    · have hrow := row_word_defect_on (bobUnit D lam P Q hn hP) (aliceUnit D lam P Q hn hP x)
        (weight lam) u (O.letters x)
        (fun j hj => hh j (by rw [← O.toFinset_eq x]; exact List.mem_toFinset.mpr hj))
        (D.rhs x) (alice_word D lam P Q hn O hP hLegal x)
      have hl3 : (O.letters x).length = 3 := (O.length x).trans (slots_card D L x)
      exact hrow.trans (by rw [hl3]; exact mul_le_mul_of_nonneg_right (by norm_num) hu)
    · exact commutator_word_defect_on (bobUnit D lam P Q hn hP) (aliceUnit D lam P Q hn hP x)
        (weight lam) u _ _
        (hh _ (L x (slotPair q).1).property) (hh _ (L x (slotPair q).2).property)
        (bob_sq D lam P Q hn hP) (alice_sq D lam P Q hn hP x) (alice_comm D lam P Q hn hP x _ _)
  calc
    _ ≤ (4 * u) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hl
    _ = _ := by rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, show u ^ 2 = _ from radius_sq D lam P Q hn L x]

end

end HaltingLCS.WeightedSchmidt
