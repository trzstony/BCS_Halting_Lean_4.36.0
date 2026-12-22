import AuxiliaryBoundedProjection
import BalancedRootEncoder
import Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
import Papers.LowTotalDegree.BCSHalting.TracialIndexReindex

/-! Actual Fin-indexed amplified coordinates for the tracial matrix quotient. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace HaltingLCS.AuxiliaryGap

open Matrix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CenterWalk (blocks embed rootEnergy blocks_energy)
open EffectiveMatrixSOS (normalizedVec norm_normalizedVec)
open TracialMatrixQuotient (BSeq norm₂)
open ALTTracialTransition (Units)
open scoped Matrix Matrix.Norms.Frobenius Kronecker

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (base need : ℕ → ℕ)

abbrev FieldAt (i : ℕ) := AuxiliaryField (need i) i

abbrev BaseIndex (i : ℕ) := Fin (base i)
abbrev ExtraIndex (i : ℕ) := AuxIndex (FieldAt need i)
abbrev ProductIndex (i : ℕ) := BaseIndex base i × ExtraIndex need i

def dimensions (i : ℕ) := Fintype.card (ProductIndex base need i)

def coordinates (i : ℕ) : ProductIndex base need i ≃ Fin (dimensions base need i) :=
  Fintype.equivFin _

abbrev LocalMatrix (i : ℕ) := AuxMatrix (FieldAt need i) (BaseIndex base i)
abbrev FinMatrix (i : ℕ) := TracialMatrixQuotient.M (dimensions base need) i
abbrev LocalUnitary (i : ℕ) := unitary (LocalMatrix base need i)
abbrev BaseMatrix (i : ℕ) := Matrix (BaseIndex base i) (BaseIndex base i) ℂ
abbrev BaseUnitary (i : ℕ) := unitary (BaseMatrix base i)

def reindexMatrix (i : ℕ) : LocalMatrix base need i ≃+* FinMatrix base need i :=
  Matrix.reindexRingEquiv ℂ (coordinates base need i)

def reindexUnit (i : ℕ) : LocalUnitary base need i →* unitary (FinMatrix base need i) :=
  TracialIndexReindex.unitaryReindex (coordinates base need i)

theorem reindexUnit_coe (i : ℕ) (U : LocalUnitary base need i) :
    (reindexUnit base need i U : FinMatrix base need i) =
      reindexMatrix base need i (U : LocalMatrix base need i) := rfl

theorem reindex_norm (i : ℕ) (X : LocalMatrix base need i) :
    ‖reindexMatrix base need i X‖ = ‖X‖ :=
  TracialIndexReindex.frobenius_reindex (coordinates base need i) X

theorem unreindex_norm (i : ℕ) (X : FinMatrix base need i) :
    ‖(reindexMatrix base need i).symm X‖ = ‖X‖ := by
  rw [← reindex_norm base need i, RingEquiv.apply_symm_apply]

theorem reindex_normalized (i : ℕ) (X : LocalMatrix base need i) :
    norm₂ (dimensions base need) i (reindexMatrix base need i X) = ‖normalizedVec X‖ := by
  rw [TracialMatrixQuotient.norm₂, norm_normalizedVec, reindex_norm]
  rfl

def auxiliaryTuple (s : Seed) : Units (dimensions base need) :=
  fun i => reindexUnit base need i (growingAuxiliaryUnitary (BaseIndex base i) (need i) i s)

def localInput (X : BSeq (dimensions base need)) (i : ℕ) : LocalMatrix base need i :=
  (reindexMatrix base need i).symm (X.val i)

def localProjection (X : BSeq (dimensions base need)) (i : ℕ) : LocalMatrix base need i :=
  auxiliaryProjection (FieldAt need i) (BaseIndex base i) (localInput base need X i)

theorem localProjection_bound {X : BSeq (dimensions base need)} {B : ℝ}
    (hB : ∀ i (Z : FinMatrix base need i), ‖X.val i * Z‖ ≤ B * ‖Z‖ ∧ ‖Z * X.val i‖ ≤ B * ‖Z‖)
    (i : ℕ) (Z : LocalMatrix base need i) :
    ‖localProjection base need X i * Z‖ ≤ B * ‖Z‖ ∧
      ‖Z * localProjection base need X i‖ ≤ B * ‖Z‖ := by
  apply auxiliaryProjection_preserves_bound
  intro W
  have h := hB i (reindexMatrix base need i W)
  have e (A : LocalMatrix base need i) := reindex_norm base need i A
  rw [e W] at h
  constructor
  · rw [← e (localInput base need X i * W), map_mul]
    simpa only [localInput, RingEquiv.apply_symm_apply] using h.1
  · rw [← e (W * localInput base need X i), map_mul]
    simpa only [localInput, RingEquiv.apply_symm_apply] using h.2

theorem reindexedProjection_bound (X : BSeq (dimensions base need)) :
    TracialMatrixQuotient.Bounded (dimensions base need)
      (fun i => reindexMatrix base need i (localProjection base need X i)) := by
  obtain ⟨B,hB,hBX⟩ := X.property
  refine ⟨B,hB,fun i Z => ?_⟩
  let f := reindexMatrix base need i
  let P := localProjection base need X i
  have h := localProjection_bound base need hBX i (f.symm Z)
  rw [unreindex_norm] at h
  constructor
  · calc
      ‖f P * Z‖ = ‖f (P * f.symm Z)‖ := by rw [map_mul, RingEquiv.apply_symm_apply]
      _ = ‖P * f.symm Z‖ := reindex_norm base need i _
      _ ≤ B * ‖Z‖ := h.1
  · calc
      ‖Z * f P‖ = ‖f (f.symm Z * P)‖ := by rw [map_mul, RingEquiv.apply_symm_apply]
      _ = ‖f.symm Z * P‖ := reindex_norm base need i _
      _ ≤ B * ‖Z‖ := h.2

def auxiliaryProjectionSeq (X : BSeq (dimensions base need)) : BSeq (dimensions base need) :=
  ⟨fun i => reindexMatrix base need i (localProjection base need X i), reindexedProjection_bound base need X⟩

theorem constant_blocks_eq_kronecker {K L : Type} [DecidableEq L] (X : Matrix K K ℂ) :
    embed (S := L) X = X ⊗ₖ (1 : Matrix L L ℂ) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  by_cases he : s = t <;> simp [embed, Matrix.blockDiagonal_apply, he]

theorem localProjection_form (X : BSeq (dimensions base need)) (i : ℕ) :
    ∃ Y₀ : BaseMatrix base i, localProjection base need X i = embed (S := ExtraIndex need i) Y₀ := by
  obtain ⟨Y₀,h⟩ := projection_amplification (FieldAt need i) (BaseIndex base i) (localInput base need X i)
  exact ⟨Y₀, h.trans (constant_blocks_eq_kronecker Y₀).symm⟩

theorem localProjection_commutes (X : BSeq (dimensions base need)) (i : ℕ) (s : Seed) :
    let A := (growingAuxiliaryUnitary (BaseIndex base i) (need i) i s : LocalMatrix base need i)
    A * localProjection base need X i = localProjection base need X i * A := by
  have hF := (auxiliary_fixed_iff (FieldAt need i) (BaseIndex base i)
    (growingAuxiliaryGenerator (need i) i) (growingAuxiliaryGenerator_generates (need i) i)
    (localProjection base need X i)).mpr
    (projection_amplification (FieldAt need i) (BaseIndex base i) (localInput base need X i))
  exact sub_eq_zero.mp (hF s)

theorem auxiliaryProjectionSeq_conj_fixed (X : BSeq (dimensions base need)) (s : Seed) :
    ALTTracialTransition.sequenceConj (dimensions base need) (auxiliaryTuple base need s)
      (auxiliaryProjectionSeq base need X) = auxiliaryProjectionSeq base need X := by
  apply Subtype.ext
  funext i
  let A := auxiliaryTuple base need s i
  let P := (auxiliaryProjectionSeq base need X).val i
  have hC : (A : FinMatrix base need i) * P = P * (A : FinMatrix base need i) := by
    have h := congrArg (reindexMatrix base need i) (localProjection_commutes base need X i s)
    change reindexMatrix base need i (_ * localProjection base need X i) =
      reindexMatrix base need i (localProjection base need X i * _) at h
    simpa only [map_mul, A, P, auxiliaryProjectionSeq, auxiliaryTuple, reindexUnit_coe] using h
  have hu : (A : FinMatrix base need i) * (A : FinMatrix base need i)ᴴ = 1 :=
    Unitary.coe_mul_star_self A
  change ALTMatrixSmoothing.conjMap A P = P
  rw [ALTMatrixSmoothing.conjMap_apply, hC, mul_assoc, hu, mul_one]


theorem coordinate_auxiliary_gap (X : BSeq (dimensions base need)) (i : ℕ) :
    norm₂ (dimensions base need) i (X.val i - (auxiliaryProjectionSeq base need X).val i) ^ 2 ≤
      (432 : ℝ)^2 * ∑ s : Seed,
        norm₂ (dimensions base need) i
          ((auxiliaryTuple base need s i : FinMatrix base need i) * X.val i -
            X.val i * (auxiliaryTuple base need s i : FinMatrix base need i)) ^ 2 := by
  have hg := growing_auxiliary_projection_gap (BaseIndex base i) (need i) i (localInput base need X i)
  have hXi : reindexMatrix base need i (localInput base need X i) = X.val i :=
    RingEquiv.apply_symm_apply _ _
  conv_lhs =>
    rw [show (auxiliaryProjectionSeq base need X).val i =
      reindexMatrix base need i (localProjection base need X i) from rfl, ← hXi, ← map_sub,
      reindex_normalized]
  have hs (s : Seed) :
      norm₂ (dimensions base need) i
        ((auxiliaryTuple base need s i : FinMatrix base need i) * X.val i -
          X.val i * (auxiliaryTuple base need s i : FinMatrix base need i)) =
        ‖normalizedVec ((growingAuxiliaryUnitary (BaseIndex base i) (need i) i s : LocalMatrix base need i) *
          localInput base need X i - localInput base need X i *
          (growingAuxiliaryUnitary (BaseIndex base i) (need i) i s : LocalMatrix base need i))‖ := by
    change norm₂ (dimensions base need) i
      ((reindexUnit base need i _ : FinMatrix base need i) * X.val i -
        X.val i * (reindexUnit base need i _ : FinMatrix base need i)) = _
    rw [reindexUnit_coe, ← hXi, ← map_mul, ← map_mul, ← map_sub, reindex_normalized]
  simp_rw [hs]
  exact hg

end

end HaltingLCS.AuxiliaryGap
