module

public import Papers.LowTotalDegree.BCSHalting.BaseSchmidtPreparation
public import Papers.LowTotalDegree.BCSHalting.BaseRoundedWords
public import Papers.LowTotalDegree.BCSHalting.BaseGapArithmetic
public import Papers.LowTotalDegree.BCSHalting.BaseRowOrder
import Mathlib.Tactic

/-! Feed the actual base game through the Schmidt error analysis and
common-cut rounding. Row words and within-row commutators are the actual
relators, with the central sign inserted exactly. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseStrategyApproximationOrdered

open Matrix Finset BaseGame BaseGapArithmetic BaseWeightedRelators BaseRowOrder
open BaseSchmidtMismatch BaseSchmidtCommutator BaseRoundedWords BaseRestrictionGap
open HaltingConjugacyWords QuantumParallelRepetition SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (D : Layout X V)

/-- The actual commutator relators, indexed here by ordered distinct pairs. -/
abbrev IncPair :=
  { p : X × V × V // p.2.1 ∈ D.support p.1 ∧ p.2.2 ∈ D.support p.1 ∧ p.2.1 ≠ p.2.2 }

abbrev Check := X ⊕ IncPair D

def word (O : Order D) : Check D → List V
  | .inl x => O.letters x
  | .inr q => [q.val.2.1, q.val.2.2, q.val.2.1, q.val.2.2]

def sign : Check D → Bool
  | .inl x => D.rhs x
  | .inr _ => false

def maxLen : ℕ := max 4 (Finset.univ.sup fun x : X => (D.support x).card)

omit [Fintype V] [DecidableEq V] [Nonempty X] in
theorem maxLen_ge_four : 4 ≤ maxLen D := le_max_left _ _

omit [Fintype V] [Nonempty X] in
theorem word_length (O : Order D) (r : Check D) : (word D O r).length ≤ maxLen D := by
  cases r with
  | inl x =>
    rw [word, O.length]
    exact (Finset.le_sup (s := Finset.univ) (f := fun x => (D.support x).card)
      (Finset.mem_univ x)).trans (le_max_right _ _)
  | inr p => exact maxLen_ge_four D

private theorem transpose_commute {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (h : Commute A B) :
    Commute A.transpose B.transpose := by
  change A.transpose * B.transpose = B.transpose * A.transpose
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h.eq]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype V] [DecidableEq V] in
private theorem transpose_prod {m : ℕ} (s : Finset V) (A : V → Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, Commute (A i) (A j)) :
    s.noncommProd (fun i => (A i).transpose) (fun i _ j _ _ => transpose_commute (h i j)) =
      (s.noncommProd A (fun i _ j _ _ => h i j)).transpose := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.noncommProd_empty, Matrix.transpose_one]
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem' _ _ _ _ hi, Matrix.transpose_mul, ih]

/-- A Hermitian involution, regarded as a unitary. -/
def asUnitary {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hs : A.IsHermitian)
    (hi : A * A = 1) : U (Fin m) :=
  ⟨A, Unitary.mem_iff.2 (by rw [Matrix.star_eq_conjTranspose, hs.eq]; exact ⟨hi, hi⟩)⟩

set_option backward.isDefEq.respectTransparency false in
omit [Fintype V] in
private theorem unitary_product_eq {m : ℕ} (l : List V) (hl : l.Nodup)
    (A : V → U (Fin m)) (h : ∀ i j, Commute ((A i : U (Fin m)) : Matrix (Fin m) (Fin m) ℂ)
      ((A j : U (Fin m)) : Matrix (Fin m) (Fin m) ℂ)) :
    ((eval A l : U (Fin m)) : Matrix (Fin m) (Fin m) ℂ) =
      l.toFinset.noncommProd (fun i => (A i : Matrix (Fin m) (Fin m) ℂ))
        (fun i _ j _ _ => h i j) := by
  rw [Finset.noncommProd_toFinset _ _ _ hl]
  unfold eval
  refine (map_list_prod (Submonoid.subtype (U (Fin m))) (l.map A)).trans ?_
  rw [List.map_map]
  rfl

variable {m : ℕ} (lam : Fin m → ℝ)
variable (P : X → POVM (V → Bool) (Fin m)) (Q : V → POVM Bool (Fin m))
variable (hn : ‖diagonalSchmidtState lam‖ = 1)

noncomputable def pureS : Strategy (game D) :=
  pureVectorStrategy (game D) (diagonalSchmidtState lam) hn P Q

abbrev IsP := GameDilation.IsProjective (pureS D lam P Q hn)

set_option backward.isDefEq.respectTransparency false in
noncomputable def alice (hP : IsP D lam P Q hn) (x : X) (j : V) : U (Fin m) :=
  let A : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.aliceObs D (pureS D lam P Q hn) x j
  asUnitary A.transpose
    ((BaseStrategyRows.aliceObs_selfAdjoint D (pureS D lam P Q hn) x j).transpose)
    (by rw [← Matrix.transpose_mul, BaseStrategyRows.aliceObs_involutive D _ hP x j,
      Matrix.transpose_one])

set_option backward.isDefEq.respectTransparency false in
noncomputable def bob (hP : IsP D lam P Q hn) (j : V) : U (Fin m) :=
  if ∃ x, j ∈ D.support x then
    asUnitary (BaseStrategyRows.bobObs D (pureS D lam P Q hn) j)
      (BaseStrategyRows.bobObs_selfAdjoint D (pureS D lam P Q hn) j)
      (BaseStrategyRows.bobObs_involutive D (pureS D lam P Q hn) hP j)
  else 1

set_option backward.isDefEq.respectTransparency false in
private theorem local_mismatch (hP : IsP D lam P Q hn) (x : X) (j : V)
    (hj : j ∈ D.support x) {p : ℝ} (hp : 0 < p) (hpx : p ≤ (game D).questionWeight x j) :
    ‖(bob D lam P Q hn hP j : Matrix (Fin m) (Fin m) ℂ) * weight lam -
      weight lam * (alice D lam P Q hn hP x j : Matrix (Fin m) (Fin m) ℂ)‖ ≤
      2 * Real.sqrt ((1 - (pureS D lam P Q hn).winProbability) / p) := by
  let S := pureS D lam P Q hn
  let A : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.aliceObs D S x j
  let B : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.bobObs D S j
  have hη : 0 ≤ 1 - S.winProbability := sub_nonneg.mpr S.winProbability_le_one
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hη hp.le)]
  unfold bob
  rw [ite_eq_left (show ∃ x, j ∈ D.support x from ⟨x, hj⟩)]
  have he : ‖B * weight lam - weight lam * A.transpose‖ ^ 2 =
      4 * BaseStrategyRows.mismatched D S x j := weighted_mismatch D P Q lam hn hP.1 hP.2 x j
  change ‖B * weight lam - weight lam * A.transpose‖ ^ 2 ≤ _
  rw [he]
  have hh := (BaseStrategyRows.mismatch_incidence D S x j (hp.trans_le hpx)).trans
    (div_le_div_of_nonneg_left hη hp hpx)
  linarith only [hh]

set_option backward.isDefEq.respectTransparency false in
theorem alice_word (O : Order D) (hP : IsP D lam P Q hn)
    (hLegal : ∀ x a, ¬ legal D x a → ((pureS D lam P Q hn).aliceMeasurement x).effect a = 0)
    (x : X) : eval (alice D lam P Q hn hP x) (O.letters x) =
      signedUnitary (Fin m) (D.rhs x) := by
  let A (j : V) : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.aliceObs D (pureS D lam P Q hn) x j
  have hC (j k : V) : Commute (A j) (A k) := BaseStrategyRows.aliceObs_commute D _ hP x j k
  apply Subtype.ext
  rw [unitary_product_eq _ (O.nodup x) (alice D lam P Q hn hP x)
    (fun i j => transpose_commute (hC i j)), O.toFinset_eq]
  change (D.support x).noncommProd (fun i => (A i).transpose) _ = _
  rw [transpose_prod _ _ hC, BaseStrategyRows.aliceObs_row_relation D _ hP hLegal]
  cases D.rhs x <;>
    simp [signedUnitary, BaseSpectral.sign, Matrix.transpose_one, Matrix.transpose_neg,
      Unitary.coe_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
-- Assemble the row-specific unitary and rectangular-matrix instances.
/-- The faithful strategy-to-approximate-representation step for any
finite base layout: every checked relator is within half the requested
tolerance when the strategy rejection is below the stated gap. -/
theorem approx_of_diagonal (O : Order D) (hP : IsP D lam P Q hn)
    (hLegal : ∀ x a, ¬ legal D x a → ((pureS D lam P Q hn).aliceMeasurement x).effect a = 0)
    (hLam : ∀ i, 0 ≤ lam i) {p ξ : ℝ} (hp : 0 < p) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 4)
    (hMass : ∀ x j, j ∈ D.support x → p ≤ (game D).questionWeight x j)
    (hLoss : let A := 3 * (Fintype.card V : ℝ) +
          (Fintype.card (Check D) : ℝ) * (maxLen D : ℝ) ^ 2
      1 - (pureS D lam P Q hn).winProbability ≤
        p * ξ ^ 4 / (64 * A ^ 2 * ((maxLen D : ℝ) + 1) ^ 4)) :
    ∃ (F : Finset (Fin m)) (Z : V → U F), F.Nonempty ∧
      (∀ j, Z j * Z j = 1) ∧ ∀ r : Check D,
        hsDistance (eval Z (word D O r) * signedUnitary F (sign D r)) 1 ≤ ξ / 2 := by
  let S := pureS D lam P Q hn
  let u := 2 * Real.sqrt ((1 - S.winProbability) / p)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let Xb := bob D lam P Q hn hP
  let Ya (x : X) := alice D lam P Q hn hP x
  have hUnit (j : V) : (Xb j : Matrix (Fin m) (Fin m) ℂ)ᴴ = Xb j := by
    unfold Xb bob
    split
    · exact (BaseStrategyRows.bobObs_selfAdjoint D S j).eq
    · exact Matrix.conjTranspose_one
  have hXi (i : V) : Xb i * Xb i = 1 := by
    apply Subtype.ext
    simpa only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.star_eq_conjTranspose, hUnit i]
      using Unitary.coe_star_mul_self (Xb i)
  have hYi (x : X) (i : V) : Ya x i * Ya x i = 1 := by
    apply Subtype.ext
    let A : Matrix (Fin m) (Fin m) ℂ := BaseStrategyRows.aliceObs D S x i
    change A.transpose * A.transpose = 1
    rw [← Matrix.transpose_mul]
    change (BaseStrategyRows.aliceObs D S x i * BaseStrategyRows.aliceObs D S x i).transpose = 1
    rw [BaseStrategyRows.aliceObs_involutive D S hP, Matrix.transpose_one]
  have hCommY (x : X) (i j : V) : Commute (Ya x i) (Ya x j) :=
    Subtype.ext (transpose_commute (BaseStrategyRows.aliceObs_commute D S hP x i j)).eq
  have hLoc (x : X) (j : V) (hj : j ∈ D.support x) :=
    local_mismatch D lam P Q hn hP x j hj hp (hMass x j hj)
  have hCom (j : V) : ‖(Xb j : Matrix (Fin m) (Fin m) ℂ) * weight lam - weight lam * Xb j‖ ≤
      Real.sqrt 2 * u := by
    by_cases hj : ∃ x, j ∈ D.support x
    · obtain ⟨x,hx⟩ := hj
      have hA := (BaseStrategyRows.aliceObs_selfAdjoint D S x j).transpose
      exact (schmidt_commutator_le _ _ (hUnit j) hA lam hLam).trans
        (mul_le_mul_of_nonneg_left (hLoc x j hx) (Real.sqrt_nonneg _))
    · simp [Xb, bob, hj, hu]
  have hrel (r : Check D) :
      ‖(((eval Xb (word D O r) * signedUnitary (Fin m) (sign D r) : U (Fin m)) :
        Matrix (Fin m) (Fin m) ℂ) - 1) * weight lam‖ ≤ (maxLen D : ℝ) * u := by
    cases r with
    | inl x =>
      have hh := row_word_defect_on Xb (Ya x) (weight lam) u (O.letters x)
        (fun j hj => hLoc x j (by rw [← O.toFinset_eq x]; exact List.mem_toFinset.mpr hj)) (D.rhs x)
        (alice_word D _ _ _ _ O hP hLegal x)
      have hh' : ((O.letters x).length : ℝ) ≤ maxLen D := by
        exact_mod_cast word_length D O (.inl x)
      exact hh.trans (mul_le_mul_of_nonneg_right hh' hu)
    | inr q =>
      have hh := commutator_word_defect_on Xb (Ya q.val.1) (weight lam) u q.val.2.1 q.val.2.2
        (hLoc _ _ q.property.1) (hLoc _ _ q.property.2.1) hXi (hYi _) (hCommY _ _ _)
      have hCoef : (4 : ℝ) ≤ maxLen D := by exact_mod_cast maxLen_ge_four D
      apply _root_.le_trans _ (mul_le_mul_of_nonneg_right hCoef hu)
      simpa only [word, sign, signedUnitary, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil,
        mul_one, inv_eq_of_mul_eq_one_right (hXi q.val.2.1),
        inv_eq_of_mul_eq_one_right (hXi q.val.2.2), mul_assoc] using hh
  have hsum : ∑ i, lam i ^ 2 = 1 := by rw [← diagonalSchmidtState_norm_sq, hn, one_pow]
  have hL : 0 ≤ (maxLen D : ℝ) := by positivity
  obtain ⟨F, Z, hF, hZ, hcert⟩ := common_signed_spectral_rounding Xb (word D O) (sign D)
    hUnit lam hLam hsum hu hL hCom hrel (fun r => by exact_mod_cast word_length D O r)
  have hV : 1 ≤ (Fintype.card V : ℝ) := by
    let _ : Nonempty V := ⟨(D.nonempty (Classical.choice ‹Nonempty X›)).choose⟩
    exact_mod_cast Fintype.card_pos
  have hb := (rounding_budget hp hξ hξ' hV (Nat.cast_nonneg _) hL
    (sub_nonneg.mpr S.winProbability_le_one) hLoss).2.2
  exact ⟨F, Z, hF, hZ, fun r => (hcert r).trans hb⟩

end Papers.LowTotalDegree.BCSHalting.BaseStrategyApproximationOrdered
