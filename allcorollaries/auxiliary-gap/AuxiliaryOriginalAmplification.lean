import AuxiliaryTracialEncoder

/-! The original unitary ultraproduct maps into the amplified one
without changing any normalized Hilbert–Schmidt distance. Its image
centralizes the auxiliary unitary family. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace HaltingLCS.AuxiliaryGap

open Matrix Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CenterWalk
open EffectiveMatrixSOS
open TracialMatrixQuotient (norm₂)
open ALTTracialTransition (Units QuotUnits)
open SlofstraSixRows (hsDistance)
open scoped Matrix Matrix.Norms.Frobenius Kronecker Topology

noncomputable section

variable (base need : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem normalized_repeated_blocks (i : ℕ) (X : BaseMatrix base i) :
    ‖normalizedVec (embed (S := ExtraIndex need i) X)‖ =
      ‖normalizedVec X‖ := by
  rw [norm_normalizedVec, norm_normalizedVec]
  apply (sq_eq_sq₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  change (‖blockDiagonal (fun _ : ExtraIndex need i => X)‖ / Real.sqrt _) ^ 2 = _
  rw [div_pow, div_pow, frobenius_sq_blocks, Fintype.card_prod, Nat.cast_mul,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs : (Fintype.card (ExtraIndex need i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card (BaseIndex base i) : ℝ), mul_div_mul_left _ _ hs]

def originalSequenceAmplification : Units base →* Units (dimensions base need) where
  toFun U i := reindexUnit base need i (originalAmplification base need i (U i))
  map_one' := funext fun i => by
    change reindexUnit base need i (originalAmplification base need i 1) = 1
    rw [map_one, map_one]
  map_mul' U W := funext fun i => by
    change reindexUnit base need i (originalAmplification base need i (U i * W i)) =
      reindexUnit base need i (originalAmplification base need i (U i)) *
        reindexUnit base need i (originalAmplification base need i (W i))
    rw [map_mul, map_mul]

theorem coordinate_amplification_distance (i : ℕ) (U W : BaseUnitary base i) :
    hsDistance (reindexUnit base need i (originalAmplification base need i U))
      (reindexUnit base need i (originalAmplification base need i W)) = hsDistance U W := by
  unfold reindexUnit
  rw [TracialIndexReindex.hsDistance_reindex]
  unfold hsDistance
  rw [originalAmplification_embed, originalAmplification_embed]
  have he : embed (S := ExtraIndex need i) (U : BaseMatrix base i) -
      embed (W : BaseMatrix base i) = embed ((U : BaseMatrix base i) - (W : BaseMatrix base i)) := by
    exact (Matrix.blockDiagonal_sub _ _).symm
  rw [he]
  simpa only [norm_normalizedVec] using
    normalized_repeated_blocks base need i ((U : BaseMatrix base i) - (W : BaseMatrix base i))

def quotientAmplification : QuotUnits base Ω →* QuotUnits (dimensions base need) Ω :=
  QuotientGroup.lift (TracialUnitaryQuotient.nullSubgroup (↑Ω : Filter ℕ) base)
    ((TracialUnitaryQuotient.q (↑Ω : Filter ℕ) (dimensions base need)).comp
      (originalSequenceAmplification base need)) (by
      intro U hU
      apply (TracialUnitaryQuotient.q_eq_one_iff (↑Ω : Filter ℕ) (dimensions base need)
        (originalSequenceAmplification base need U)).mpr
      have h (i : ℕ) :
          hsDistance (originalSequenceAmplification base need U i) 1 = hsDistance (U i) 1 := by
        have ho := congrFun (map_one (originalSequenceAmplification base need)) i
        change originalSequenceAmplification base need 1 i = 1 at ho
        rw [← ho]
        exact coordinate_amplification_distance base need i (U i) 1
      change Tendsto (fun i => hsDistance (U i) 1) Ω (𝓝 0) at hU
      simpa only [h] using hU)

theorem quotientAmplification_q (U : Units base) :
    quotientAmplification base need Ω (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base U) =
      TracialUnitaryQuotient.q (↑Ω : Filter ℕ) (dimensions base need) (originalSequenceAmplification base need U) :=
  rfl

theorem quotientAmplification_injective : Function.Injective (quotientAmplification base need Ω) := by
  intro U W h
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective
    (TracialUnitaryQuotient.nullSubgroup (↑Ω : Filter ℕ) base) U
  obtain ⟨W,rfl⟩ := QuotientGroup.mk'_surjective
    (TracialUnitaryQuotient.nullSubgroup (↑Ω : Filter ℕ) base) W
  change quotientAmplification base need Ω (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base U) =
    quotientAmplification base need Ω (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base W) at h
  rw [quotientAmplification_q, quotientAmplification_q, TracialUnitaryQuotient.q_eq_iff] at h
  change TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base U =
    TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base W
  rw [TracialUnitaryQuotient.q_eq_iff]
  have he (i : ℕ) := coordinate_amplification_distance base need i (U i) (W i)
  exact h.congr' (Eventually.of_forall fun i => he i)

theorem originalSequence_commutes_auxiliary (U : Units base) (s : Seed) :
    Commute (originalSequenceAmplification base need U) (auxiliaryTuple base need s) := by
  funext i
  change Commute (reindexUnit base need i (originalAmplification base need i (U i)))
    (reindexUnit base need i (growingAuxiliaryUnitary (BaseIndex base i) (need i) i s))
  apply Commute.map
  change originalAmplification base need i (U i) *
      growingAuxiliaryUnitary (BaseIndex base i) (need i) i s =
    growingAuxiliaryUnitary (BaseIndex base i) (need i) i s * originalAmplification base need i (U i)
  apply Subtype.ext
  let W : Matrix (ExtraIndex need i) (ExtraIndex need i) ℂ :=
    reducedMatrixRep (FieldAt need i) (generator (growingAuxiliaryGenerator (need i) i) s)
  change (originalAmplification base need i (U i) : LocalMatrix base need i) *
      ((1 : BaseMatrix base i) ⊗ₖ W) =
    ((1 : BaseMatrix base i) ⊗ₖ W) * (originalAmplification base need i (U i) : LocalMatrix base need i)
  rw [originalAmplification_embed, constant_blocks_eq_kronecker]
  simp only [← mul_kronecker_mul, one_mul, mul_one]

theorem quotientAmplification_commutes_auxiliary (U : QuotUnits base Ω) (s : Seed) :
    Commute (quotientAmplification base need Ω U)
      (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) (dimensions base need) (auxiliaryTuple base need s)) := by
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective
    (TracialUnitaryQuotient.nullSubgroup (↑Ω : Filter ℕ) base) U
  change Commute (quotientAmplification base need Ω (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base U)) _
  rw [quotientAmplification_q]
  exact (originalSequence_commutes_auxiliary base need U s).map
    (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) (dimensions base need))

end

end HaltingLCS.AuxiliaryGap
