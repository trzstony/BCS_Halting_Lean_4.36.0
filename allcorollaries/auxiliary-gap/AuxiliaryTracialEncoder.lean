import AuxiliaryTracialCoordinates
import Papers.LowTotalDegree.BCSHalting.ComplexSpanAngle

/-! Move the two finite encoder comparisons and the auxiliary projection
gap to the actual completed tracial conjugation action. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace HaltingLCS.AuxiliaryGap

open Matrix Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CenterWalk
open TracialMatrixQuotient (BSeq norm₂)
open ALTTracialTransition ALTTracialEnergy ALTMatrixSmoothing
open TracialHilbertAction TracialDenseBounds
open scoped Matrix Matrix.Norms.Frobenius Kronecker Topology BigOperators

noncomputable section

variable (base need : ℕ → ℕ)

def originalAmplification (i : ℕ) : BaseUnitary base i →* LocalUnitary base need i where
  toFun U := blocks (fun _ => U)
  map_one' := Subtype.ext blockDiagonal_one
  map_mul' U V := Subtype.ext (blockDiagonal_mul (fun _ => (U : BaseMatrix base i))
    (fun _ => (V : BaseMatrix base i)))

theorem originalAmplification_embed (i : ℕ) (U : BaseUnitary base i) :
    (originalAmplification base need i U : LocalMatrix base need i) = embed (U : BaseMatrix base i) := rfl

theorem extraIndex_has_room (i : ℕ) :
    need i ≤ Module.finrank ℂ (Reduced (Points (FieldAt need i))) := by
  have h := growing_auxiliary_has_room (need i) i
  rw [Fintype.card_fin] at h
  exact (Nat.le_add_right _ _).trans h

instance extraIndexNonempty (i : ℕ) : Nonempty (ExtraIndex need i) := by
  apply Fintype.card_pos_iff.mp
  rw [growing_auxiliary_dimension]
  positivity

theorem originalAmplification_energy (i : ℕ) (U : BaseUnitary base i) (Y : BaseMatrix base i) :
    rootEnergy (originalAmplification base need i U) (embed (S := ExtraIndex need i) Y) =
      rootEnergy U Y := by
  change rootEnergy (blocks (fun _ : ExtraIndex need i => U)) (embed _) = _
  rw [blocks_energy]
  simp

theorem coordinate_displacement_sq_reindex (i : ℕ) (U : LocalUnitary base need i) (Y : LocalMatrix base need i) :
    norm₂ (dimensions base need) i
        (conjMap (reindexUnit base need i U) (reindexMatrix base need i Y) -
          reindexMatrix base need i Y) ^ 2 = rootEnergy U Y := by
  unfold norm₂ rootEnergy
  rw [← comm_norm_eq_conj, reindexUnit_coe, ← map_mul, ← map_mul, ← map_sub, reindex_norm]
  rfl

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, AddCommGroup (V i)]
variable [∀ i, Module (ZMod 2) (V i)]

abbrev RootFamily := ∀ i, V i →+ Additive (BaseUnitary base i)

def encodedUnitary (T : RootFamily base (V := V)) (i : ℕ) : LocalUnitary base need i :=
  blocks (fun s : ExtraIndex need i => (T i (balancedLabel s)).toMul)

def encoder (T : RootFamily base (V := V)) : Units (dimensions base need) :=
  fun i => reindexUnit base need i (encodedUnitary base need T i)

def rootSequence (T : RootFamily base (V := V)) (a : ∀ i, V i) : Units (dimensions base need) :=
  fun i => reindexUnit base need i (originalAmplification base need i (T i (a i)).toMul)

theorem coordinate_encoder_lower (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (T : RootFamily base (V := V)) (X : BSeq (dimensions base need)) (a : ∀ i, V i) (i : ℕ) :
    let dim := dimensions base need
    let Y := (auxiliaryProjectionSeq base need X).val i
    norm₂ dim i (conjMap (rootSequence base need T a i) Y - Y) ^ 2 ≤
      4 * norm₂ dim i (conjMap (encoder base need T i) Y - Y) ^ 2 := by
  classical
  obtain ⟨Y₀,hY₀⟩ := localProjection_form base need X i
  change norm₂ _ i (conjMap (reindexUnit base need i (originalAmplification base need i (T i (a i)).toMul))
    (reindexMatrix base need i (localProjection base need X i)) -
      reindexMatrix base need i (localProjection base need X i)) ^ 2 ≤
      4 * norm₂ _ i (conjMap (reindexUnit base need i (encodedUnitary base need T i))
        (reindexMatrix base need i (localProjection base need X i)) -
          reindexMatrix base need i (localProjection base need X i)) ^ 2
  rw [hY₀, coordinate_displacement_sq_reindex, coordinate_displacement_sq_reindex,
    originalAmplification_energy]
  let _ : FiniteDimensional (ZMod 2) (V i) := Module.Finite.of_fg_top ⟨Finset.univ, by simp⟩
  exact balanced_encoder_worst_root ((hCard i).trans (extraIndex_has_room need i))
    (Module.finBasis (ZMod 2) (V i)) (T i) Y₀ (a i)

theorem coordinate_encoder_upper (T : RootFamily base (V := V)) (X : BSeq (dimensions base need)) :
    ∃ a : ∀ i, V i, ∀ i,
      let dim := dimensions base need
      let Y := (auxiliaryProjectionSeq base need X).val i
      norm₂ dim i (conjMap (encoder base need T i) Y - Y) ^ 2 ≤
        norm₂ dim i (conjMap (rootSequence base need T a i) Y - Y) ^ 2 := by
  classical
  have hp (i : ℕ) : ∃ Y₀ : BaseMatrix base i,
      localProjection base need X i = embed (S := ExtraIndex need i) Y₀ :=
    localProjection_form base need X i
  choose Y₀ hY₀ using hp
  have hfin (i : ℕ) : ∃ a : V i, ∀ b : V i, rootEnergy (T i b).toMul (Y₀ i) ≤ rootEnergy (T i a).toMul (Y₀ i) :=
    Finite.exists_max (fun b => rootEnergy (T i b).toMul (Y₀ i))
  choose a ha using hfin
  refine ⟨a, fun i => ?_⟩
  change norm₂ _ i (conjMap (reindexUnit base need i (encodedUnitary base need T i))
      (reindexMatrix base need i (localProjection base need X i)) -
        reindexMatrix base need i (localProjection base need X i)) ^ 2 ≤
    norm₂ _ i (conjMap (reindexUnit base need i (originalAmplification base need i (T i (a i)).toMul))
      (reindexMatrix base need i (localProjection base need X i)) -
        reindexMatrix base need i (localProjection base need X i)) ^ 2
  rw [hY₀, coordinate_displacement_sq_reindex, coordinate_displacement_sq_reindex,
    originalAmplification_energy, encodedUnitary, blocks_energy]
  exact Finset.expect_le Finset.univ_nonempty (fun s _ => ha i (balancedLabel s))

variable (Ω : Ultrafilter ℕ)

abbrev completedRep (dim : ℕ → ℕ) : QuotUnits dim Ω →* (L2 dim Ω ≃ₗᵢ[ℂ] L2 dim Ω) :=
  ComplexSpanAngle.ofGroupIsometries (action dim Ω (MonoidHom.id (QuotUnits dim Ω)))

abbrev completedUnitIso (dim : ℕ → ℕ) (u : Units dim) : L2 dim Ω ≃ₗᵢ[ℂ] L2 dim Ω :=
  completedRep Ω dim (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim u)

theorem completed_displacement_limit (dim : ℕ → ℕ) (U : Units dim) (X : BSeq dim) :
    Tendsto (fun i => norm₂ dim i (conjMap (U i) (X.val i) - X.val i)) Ω
      (𝓝 ‖completedUnitIso Ω dim U (dense dim Ω X) - dense dim Ω X‖) := by
  have h := dense_dist_limit dim Ω (sequenceConj dim U X) X
  have he (i : ℕ) : (sequenceConj dim U X).val i = conjMap (U i) (X.val i) :=
    evaluate_conj dim U X i
  have hact (z : L2 dim Ω) : completedUnitIso Ω dim U z = completedConj dim Ω U z := rfl
  simpa only [he, dense_sequenceConj, hact] using h

theorem completed_auxiliary_gap_dense (X : BSeq (dimensions base need)) :
    let dim := dimensions base need
    let x := dense dim Ω X
    let y := dense dim Ω (auxiliaryProjectionSeq base need X)
    ‖x-y‖ ^ 2 ≤ (432 : ℝ)^2 * ∑ s : Seed, ‖completedUnitIso Ω dim (auxiliaryTuple base need s) x - x‖ ^ 2 := by
  let dim := dimensions base need
  let Y := auxiliaryProjectionSeq base need X
  change ‖dense dim Ω X - dense dim Ω Y‖ ^ 2 ≤ _
  apply le_of_tendsto_of_tendsto ((dense_dist_limit dim Ω X Y).pow 2)
    (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun s _ =>
      (completed_displacement_limit Ω dim (auxiliaryTuple base need s) X).pow 2)))
  apply Eventually.of_forall
  intro i
  have h := coordinate_auxiliary_gap base need X i
  simpa only [norm₂, comm_norm_eq_conj] using h

theorem completed_encoder_lower (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (T : RootFamily base (V := V)) (X : BSeq (dimensions base need)) (a : ∀ i, V i) :
    let dim := dimensions base need
    let y := dense dim Ω (auxiliaryProjectionSeq base need X)
    ‖completedUnitIso Ω dim (rootSequence base need T a) y - y‖ ≤
      2 * ‖completedUnitIso Ω dim (encoder base need T) y - y‖ := by
  let dim := dimensions base need
  let Y := auxiliaryProjectionSeq base need X
  dsimp only
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  apply le_of_tendsto_of_tendsto ((completed_displacement_limit Ω dim (rootSequence base need T a) Y).pow 2)
    (tendsto_const_nhds.mul ((completed_displacement_limit Ω dim (encoder base need T) Y).pow 2))
  apply Eventually.of_forall
  intro i
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using coordinate_encoder_lower base need hCard T X a i

theorem completed_encoder_upper (T : RootFamily base (V := V)) (X : BSeq (dimensions base need)) :
    ∃ a : ∀ i, V i,
      let dim := dimensions base need
      let y := dense dim Ω (auxiliaryProjectionSeq base need X)
      ‖completedUnitIso Ω dim (encoder base need T) y - y‖ ≤
        ‖completedUnitIso Ω dim (rootSequence base need T a) y - y‖ := by
  obtain ⟨a,ha⟩ := coordinate_encoder_upper base need T X
  refine ⟨a, ?_⟩
  let dim := dimensions base need
  let Y := auxiliaryProjectionSeq base need X
  dsimp only
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact le_of_tendsto_of_tendsto ((completed_displacement_limit Ω dim (encoder base need T) Y).pow 2)
    ((completed_displacement_limit Ω dim (rootSequence base need T a) Y).pow 2) (Eventually.of_forall ha)

end

end HaltingLCS.AuxiliaryGap
