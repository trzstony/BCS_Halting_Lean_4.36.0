module

public import Papers.LowTotalDegree.StrategyOutcomes
import Mathlib.Tactic

/-! Perfect completeness' measurement step. A supported pair of commuting
projective answer measurements has a consistent joint projective measurement,
and a prediction which reads only one answer uses only that player's original
measurement. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix
open scoped ComplexOrder

variable {A B L R H : Type} [Fintype A] [Fintype B]
  [Fintype H] [DecidableEq H]

local notation "Sq" => Matrix H H ℂ

/-- State-dependent consistency of a local operator with its copy on the
opposite side, in coefficient-matrix convention. -/
def CopyConsistent (Z E : Sq) : Prop := E * Z = Z * Eᵀ

omit [DecidableEq H] in
private theorem commuting_product_square (E F : Sq) (h : Commute E F)
    (hE : E * E = E) (hF : F * F = F) : (E * F) * (E * F) = E * F := by
  calc
    _ = (E * (F * E)) * F := by simp only [Matrix.mul_assoc]
    _ = (E * (E * F)) * F := by rw [← h.eq]
    _ = (E * E) * (F * F) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE, hF]

/-- The exact joint product measurement used for one supported question pair. -/
def commutingJoint (M : POVM A H) (N : POVM B H) (hM : IsProjPOVM M)
    (hcomm : ∀ a b, Commute (M.effect a) (N.effect b)) : POVM (A × B) H where
  effect u := M.effect u.1 * N.effect u.2
  posSemidef u := by
    have h := (N.posSemidef u.2).mul_mul_conjTranspose_same (M.effect u.1)
    rw [(M.posSemidef u.1).isHermitian.eq, Matrix.mul_assoc, ← (hcomm u.1 u.2).eq,
      ← Matrix.mul_assoc, hM u.1] at h
    exact h
  sum_effect := by
    rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_sum, N.sum_effect, Matrix.mul_one, M.sum_effect]

theorem commutingJoint_projective (M : POVM A H) (N : POVM B H)
    (hM : IsProjPOVM M) (hN : IsProjPOVM N)
    (hcomm : ∀ a b, Commute (M.effect a) (N.effect b)) :
    IsProjPOVM (commutingJoint M N hM hcomm) := fun u =>
  commuting_product_square _ _ (hcomm u.1 u.2) (hM u.1) (hN u.2)

omit [DecidableEq H] in
private theorem copyConsistent_product (Z E F : Sq) (h : Commute E F)
    (hE : CopyConsistent Z E) (hF : CopyConsistent Z F) : CopyConsistent Z (E * F) := by
  unfold CopyConsistent at hE hF ⊢
  calc
    _ = E * (F * Z) := Matrix.mul_assoc _ _ _
    _ = (E * Z) * Fᵀ := by rw [hF, Matrix.mul_assoc]
    _ = Z * (Eᵀ * Fᵀ) := by rw [hE, Matrix.mul_assoc]
    _ = _ := by rw [h.eq, Matrix.transpose_mul]

theorem commutingJoint_consistent (Z : Sq) (M : POVM A H) (N : POVM B H)
    (hM : IsProjPOVM M) (hcomm : ∀ a b, Commute (M.effect a) (N.effect b))
    (hMZ : ∀ a, CopyConsistent Z (M.effect a)) (hNZ : ∀ b, CopyConsistent Z (N.effect b))
    (u : A × B) :
    CopyConsistent Z ((commutingJoint M N hM hcomm).effect u) :=
  copyConsistent_product Z _ _ (hcomm u.1 u.2) (hMZ u.1) (hNZ u.2)

/-- The original pair probabilities are precisely the single joint measurement's
outcome weights, by transferring Bob's projector across the same state. -/
theorem commutingJoint_outcome_probability (ψ : EuclideanSpace ℂ (H × H))
    (M : POVM A H) (N : POVM B H) (hM : IsProjPOVM M)
    (hcomm : ∀ a b, Commute (M.effect a) (N.effect b))
    (hNZ : ∀ b, CopyConsistent (coeff ψ) (N.effect b)) (a : A) (b : B) :
    (M.kronecker N).prob ψ (a, b) =
      ((coeff ψ)ᴴ * ((commutingJoint M N hM hcomm).effect (a, b) * coeff ψ)).trace.re := by
  rw [prob_trace]
  change ((coeff ψ)ᴴ * (M.effect a * coeff ψ * (N.effect b)ᵀ)).trace.re =
    ((coeff ψ)ᴴ * ((M.effect a * N.effect b) * coeff ψ)).trace.re
  rw [Matrix.mul_assoc (M.effect a), Matrix.mul_assoc (M.effect a), hNZ b]

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- Player-one prediction is computable from that player's original measurement. -/
theorem commutingJoint_left_readout (M : POVM A H) (N : POVM B H)
    (hM : IsProjPOVM M) (hcomm : ∀ a b, Commute (M.effect a) (N.effect b)) (f : A → L) :
    mapOutcome (f ∘ Prod.fst) (commutingJoint M N hM hcomm) = mapOutcome f M := by
  apply POVM.ext
  intro z
  simp only [mapOutcome_effect, sum_filter, Fintype.sum_prod_type, Function.comp_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases hz : f a = z
  · simp only [hz, ite_true, commutingJoint, ← Matrix.mul_sum, N.sum_effect, Matrix.mul_one]
  · simp [hz]

/-- Player-two prediction is computable from that player's original measurement. -/
theorem commutingJoint_right_readout (M : POVM A H) (N : POVM B H)
    (hM : IsProjPOVM M) (hcomm : ∀ a b, Commute (M.effect a) (N.effect b)) (f : B → L) :
    mapOutcome (f ∘ Prod.snd) (commutingJoint M N hM hcomm) = mapOutcome f N := by
  apply POVM.ext
  intro z
  simp only [mapOutcome_effect, sum_filter, Fintype.sum_prod_type, Function.comp_apply]
  rw [Finset.sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))]
  refine sum_congr rfl fun b _ => ?_
  by_cases hz : f b = z
  · simp only [hz, ite_true, commutingJoint, ← Matrix.sum_mul, M.sum_effect, Matrix.one_mul]
  · simp [hz]

/-- Every response obtained by relabeling the joint outcome is consistent,
and any two responses obtained this way commute. -/
theorem consistent_commuting_readouts (Z : Sq) (P : POVM A H) (hP : IsProjPOVM P)
    (hZ : ∀ a, CopyConsistent Z (P.effect a)) (f : A → L) (g : A → R) (l : L) (r : R) :
    CopyConsistent Z ((mapOutcome f P).effect l) ∧
      Commute ((mapOutcome f P).effect l) ((mapOutcome g P).effect r) := by
  classical
  constructor
  · unfold CopyConsistent
    simp only [mapOutcome_effect, Matrix.sum_mul, Matrix.transpose_sum, Matrix.mul_sum]
    exact sum_congr rfl fun a _ => hZ a
  · have horth := Round.orth_of_sum_one (fun a => ⟨(P.posSemidef a).isHermitian.eq, hP a⟩)
      P.sum_effect
    unfold Commute SemiconjBy
    simp only [mapOutcome_effect, Matrix.sum_mul, Matrix.mul_sum]
    rw [Finset.sum_comm (s := univ.filter (fun a => g a = r))]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    · rw [horth a b e, horth b a (Ne.symm e)]

end Papers.LowTotalDegree.Tuple
