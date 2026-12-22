module

public import Papers.LowTotalDegree.BCSHalting.BaseGameGapOrdered
public import Papers.LowTotalDegree.BCSHalting.BaseCertifiedObstruction
import Mathlib.Tactic

/-! The free-group relators of the actual base layout. The rounded tuple
satisfies involutions and centrality of the assigned -I exactly, so only
the two families of weighted relators contribute to its error budget. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSolutionPresentationOrdered

open Matrix Equiv Finset QuantumParallelRepetition
open BaseGame BaseStrategyApproximationOrdered BaseWeightedRelators BaseGameGapOrdered
open BaseRestrictionGap
open SlofstraSixRows HaltingConjugacyWords BaseNormalClosureCertificate BaseRowOrder
open scoped Matrix.Norms.Frobenius

variable {X V K : Type}
variable (D : Layout X V)

/-- The variable generators and one distinguished central involution. -/
abbrev Gen (V : Type) := V ⊕ Unit

abbrev J (V : Type) : FreeGroup (Gen V) := FreeGroup.of (.inr ())

abbrev checkIdx := Check D ⊕ (Gen V ⊕ V)

def genWord (w : List V) : FreeGroup (Gen V) :=
  eval (fun j => FreeGroup.of (.inl j)) w

def relator [DecidableEq V] (O : Order D) : checkIdx D → FreeGroup (Gen V)
  | .inl c => genWord (word D O c) * (if sign D c then J V else 1)
  | .inr (.inl j) => FreeGroup.of j * FreeGroup.of j
  | .inr (.inr j) => J V * FreeGroup.of (.inl j) * (J V)⁻¹ * (FreeGroup.of (.inl j))⁻¹

def liftTuple {n : Type} [Fintype n] [DecidableEq n] (Z : V → U n) :
    FreeGroup (Gen V) →* U n :=
  FreeGroup.lift (Sum.elim Z (fun _ => -1))

theorem liftTuple_J {n : Type} [Fintype n] [DecidableEq n] (Z : V → U n) :
    liftTuple Z (J V) = -1 := FreeGroup.lift_apply_of

theorem liftTuple_word {n : Type} [Fintype n] [DecidableEq n]
    (Z : V → U n) (w : List V) : liftTuple Z (genWord w) = eval Z w := by
  induction w with
  | nil => simp [genWord]
  | cons j w ih =>
    change liftTuple Z (FreeGroup.of (.inl j) * genWord w) = Z j * eval Z w
    rw [map_mul, ih]
    exact congrArg (· * eval Z w) FreeGroup.lift_apply_of

theorem liftTuple_check [DecidableEq V] (O : Order D) {n : Type} [Fintype n] [DecidableEq n]
    (Z : V → U n) (c : Check D) :
    liftTuple Z (relator D O (.inl c)) = eval Z (word D O c) * signedUnitary n (sign D c) := by
  simp only [relator, map_mul, liftTuple_word]
  cases sign D c <;> simp [signedUnitary, liftTuple_J]

/-- The actual rounded word errors imply the approximate matrix-representation
premise needed by the normal-closure certificate. -/
theorem all_relators_error [DecidableEq V] (O : Order D) {n : Type} [Fintype n] [DecidableEq n]
    (Z : V → U n) (hZ : ∀ j, Z j * Z j = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hCheck : ∀ c : Check D,
      hsDistance (eval Z (word D O c) * signedUnitary n (sign D c)) 1 ≤ ξ) :
    ∀ k : checkIdx D, hsDistance (liftTuple Z (relator D O k)) 1 ≤ ξ := by
  rintro (c | (j | j))
  · rw [liftTuple_check]
    exact hCheck c
  · cases j with
    | inl j =>
      have he : liftTuple Z (relator D O (.inr (.inl (.inl j)))) = 1 := by
        simpa only [relator, map_mul, liftTuple, FreeGroup.lift_apply_of, Sum.elim_inl]
          using hZ j
      rw [he]
      simpa only [hsDistance, sub_self, norm_zero, zero_div] using hξ
    | inr _ =>
      have he : liftTuple Z (relator D O (.inr (.inl (.inr ())))) = 1 := by
        rw [relator, map_mul]
        change liftTuple Z (J V) * liftTuple Z (J V) = _
        rw [liftTuple_J, neg_mul_neg, mul_one]
      rw [he]
      simpa only [hsDistance, sub_self, norm_zero, zero_div] using hξ
  · have he : liftTuple Z (relator D O (.inr (.inr j))) = 1 := by
      simp only [relator, map_mul, map_inv, liftTuple_J]
      rw [neg_mul, one_mul, inv_neg, inv_one, neg_mul_neg, mul_one, mul_inv_cancel]
    rw [he]
    simpa only [hsDistance, sub_self, norm_zero, zero_div] using hξ

/-- The numerical tolerance returned by a valid symbolic certificate list. -/
def certifiedTolerance [DecidableEq V] [Fintype K] (O : Order D)
    {old : K → FreeGroup (Gen V)} {w a j t : FreeGroup (Gen V)}
    (S : Certificates (relator D O) old w a j t (J V)) (d : ℚ) : ℚ :=
  min d (1 / 4) / (S.depth : ℚ)

theorem certifiedTolerance_pos [DecidableEq V] [Fintype K] (O : Order D)
    {old : K → FreeGroup (Gen V)} {w a j t : FreeGroup (Gen V)}
    (S : Certificates (relator D O) old w a j t (J V)) {d : ℚ} (hd : 0 < d) :
    0 < certifiedTolerance D O S d := by
  have hN : 0 < (S.depth : ℚ) := by exact_mod_cast S.depth_pos
  exact div_pos (lt_min hd (by norm_num)) hN

theorem certifiedTolerance_le [DecidableEq V] [Fintype K] (O : Order D)
    {old : K → FreeGroup (Gen V)} {w a j t : FreeGroup (Gen V)}
    (S : Certificates (relator D O) old w a j t (J V)) {d : ℚ} (hd : 0 ≤ d) :
    certifiedTolerance D O S d ≤ 1 / 4 := by
  have hN1 : (1 : ℚ) ≤ S.depth := by exact_mod_cast S.depth_pos
  apply (div_le_self (a := min d (1 / 4)) (le_min hd (by norm_num)) hN1).trans
  exact min_le_right _ _

/-- A computable certificate list determines the rational gap itself,
not merely an existential witness to a gap. -/
theorem base_gap_of_certificates [Fintype X] [Fintype V] [DecidableEq V] [Fintype K]
    [Nonempty X] (O : Order D)
    {old : K → FreeGroup (Gen V)} {w a j t : FreeGroup (Gen V)}
    (S : Certificates (relator D O) old w a j t (J V)) (d : ℚ) (hd : 0 < d)
    (hOldNo : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
      (φ : FreeGroup (Gen V) →* U n), (∀ k, hsDistance (φ (old k)) 1 ≤ (d : ℝ)) →
        hsDistance (φ w) 1 < 1 / 2) :
    entangledValue (game D) ≤ 1 - (baseGap D (certifiedTolerance D O S d) : ℝ) := by
  let ξ := certifiedTolerance D O S d
  have hξ : 0 < ξ := certifiedTolerance_pos D O S hd
  have hξ' : ξ ≤ 1 / 4 := certifiedTolerance_le D O S hd.le
  apply value_le_one_sub_gap D O hξ hξ'
  intro m F hF Z hZ hChecks
  let _ : Nonempty F := ⟨⟨hF.choose, hF.choose_spec⟩⟩
  have hξr : 0 ≤ (ξ : ℝ) := by exact_mod_cast hξ.le
  have he : (ξ : ℝ) = min (d : ℝ) (1 / 4) / S.depth := by
    simp [ξ, certifiedTolerance]
  apply S.excludes_approximation (liftTuple Z) (d : ℝ) (by exact_mod_cast hd.le)
    (liftTuple_J Z) (hOldNo (liftTuple Z))
  rw [← he]
  exact all_relators_error D O Z hZ hξr hChecks

/-- The existential bound when only exact deductions are supplied. -/
theorem base_gap_of_deductions [Fintype X] [Fintype V] [DecidableEq V] [Finite K]
    [Nonempty X] (O : Order D)
    (old : K → FreeGroup (Gen V)) (w a j t : FreeGroup (Gen V))
    (H : Deductions (relator D O) old w a j t (J V)) (d : ℚ) (hd : 0 < d)
    (hOldNo : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
      (φ : FreeGroup (Gen V) →* U n), (∀ k, hsDistance (φ (old k)) 1 ≤ (d : ℝ)) →
        hsDistance (φ w) 1 < 1 / 2) :
    ∃ ξ : ℚ, 0 < ξ ∧ 0 < baseGap D ξ ∧
      entangledValue (game D) ≤ 1 - (baseGap D ξ : ℝ) := by
  let _ : Fintype K := Fintype.ofFinite K
  let S := H.certificates
  have hξ := certifiedTolerance_pos D O S hd
  exact ⟨_, hξ, baseGap_pos D hξ, base_gap_of_certificates D O S d hd hOldNo⟩

end Papers.LowTotalDegree.BCSHalting.BaseSolutionPresentationOrdered
