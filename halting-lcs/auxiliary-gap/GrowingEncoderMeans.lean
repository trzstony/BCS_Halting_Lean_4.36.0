import AuxiliaryTracialEncoder
import Papers.LowTotalDegree.BCSHalting.ALTLowTransport

/-! At each actual amplified coordinate the square displacement of the balanced
encoder and the uniform coefficient mean control each other, up to the auxiliary
projection residual. The comparison is independent of the coefficient dimension. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 150000

namespace HaltingLCS.AuxiliaryGap

open Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CenterWalk
open TracialMatrixQuotient (BSeq norm₂)
open scoped Matrix Matrix.Norms.Frobenius BigOperators

noncomputable section

private theorem weighted_expect_upper {S V : Type} [Fintype S] [Fintype V]
    [Nonempty S] [Nonempty V] [DecidableEq V] (label : S → V)
    (hweight : ∀ a, (#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) /
      (Fintype.card S : ℝ) ≤ 2 / (Fintype.card V : ℝ))
    (e : V → ℝ) (he : ∀ a, 0 ≤ e a) :
    (𝔼 s, e (label s)) ≤ 2 * (𝔼 a, e a) := by
  have hsum : (∑ s, e (label s)) =
      ∑ a : V, (#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) * e a := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset V)) (g := label)
      (fun s _ => Finset.mem_univ (label s)) (fun s => e (label s))]
    apply Finset.sum_congr rfl
    intro a _
    have hf (s : S) (hs : s ∈ (Finset.univ.filter fun s => label s = a)) :
        e (label s) = e a := by rw [(Finset.mem_filter.1 hs).2]
    simp_rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum,
    Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc
    _ = ((#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) /
        (Fintype.card S : ℝ)) * e a := by ring
    _ ≤ (2 / (Fintype.card V : ℝ)) * e a :=
      mul_le_mul_of_nonneg_right (hweight a) (he a)
    _ = _ := by ring

def coordinateUnitEnergy (dim : ℕ → ℕ) (i : ℕ)
    (U : unitary (TracialMatrixQuotient.M dim i))
    (Z : TracialMatrixQuotient.M dim i) : ℝ :=
  norm₂ dim i ((U : TracialMatrixQuotient.M dim i) * Z - Z * U) ^ 2

theorem coordinateUnitEnergy_eq_rootEnergy (dim : ℕ → ℕ) (i : ℕ)
    (U : unitary (TracialMatrixQuotient.M dim i))
    (Z : TracialMatrixQuotient.M dim i) :
    coordinateUnitEnergy dim i U Z = rootEnergy U Z := by
  simp only [coordinateUnitEnergy, rootEnergy, norm₂, Fintype.card_fin]

theorem coordinateUnitEnergy_eq_conj (dim : ℕ → ℕ) (i : ℕ)
    (U : unitary (TracialMatrixQuotient.M dim i))
    (Z : TracialMatrixQuotient.M dim i) :
    coordinateUnitEnergy dim i U Z =
      norm₂ dim i (ALTMatrixSmoothing.conjMap U Z - Z) ^ 2 := by
  simp only [coordinateUnitEnergy, norm₂, ALTTracialEnergy.comm_norm_eq_conj]

private theorem rescale_energy_perturb {a b c d : ℝ}
    (h : a / (4 * d) ≤ 2 * (b / (4 * d)) + 2 * (c / d)) :
    a / d ≤ 2 * (b / d) + 8 * (c / d) := by
  have e (x : ℝ) : x / (4 * d) = (x / d) / 4 := by rw [div_div, mul_comm d]
  rw [e a, e b] at h
  linarith only [h]

theorem coordinateUnitEnergy_compare (dim : ℕ → ℕ) (i : ℕ)
    (U : unitary (TracialMatrixQuotient.M dim i))
    (X Y : TracialMatrixQuotient.M dim i) :
    coordinateUnitEnergy dim i U X ≤
      2 * coordinateUnitEnergy dim i U Y + 8 * norm₂ dim i (X - Y) ^ 2 := by
  by_cases hd : dim i = 0
  · simp [coordinateUnitEnergy, norm₂, hd]
  let _ : NeZero (dim i) := ⟨hd⟩
  have h := ALTLowTransport.energy_perturb (fun _ : Unit => U) Y X
  simp only [coordinateUnitEnergy, norm₂, div_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ dim i by positivity)]
  apply rescale_energy_perturb
  simpa only [ALTNormalizedCoarea.normalizedEnergy, ALTNormalizedCoarea.denom,
    ALTProjectionTrace.normalizedDistSq, ALTMatrixCoarea.energy, Fintype.sum_unique,
    Fintype.card_unique, Fintype.card_fin, Nat.cast_one, mul_one] using h

variable (base need : ℕ → ℕ)

theorem coordinateUnitEnergy_reindex (i : ℕ) (U : LocalUnitary base need i)
    (Y : LocalMatrix base need i) :
    coordinateUnitEnergy (dimensions base need) i (reindexUnit base need i U)
      (reindexMatrix base need i Y) = rootEnergy U Y := by
  unfold coordinateUnitEnergy rootEnergy norm₂
  rw [reindexUnit_coe, ← map_mul, ← map_mul, ← map_sub, reindex_norm]
  rfl

def coordinate_auxiliaryEnergy (i : ℕ) (Z : FinMatrix base need i) : ℝ :=
  ∑ s : Seed, coordinateUnitEnergy (dimensions base need) i (auxiliaryTuple base need s i) Z

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, AddCommGroup (V i)]
variable [∀ i, Module (ZMod 2) (V i)]

def coordinate_coefficientMean (T : RootFamily base (V := V))
    (i : ℕ) (Z : FinMatrix base need i) : ℝ :=
  𝔼 a : V i, coordinateUnitEnergy (dimensions base need) i
    (reindexUnit base need i (originalAmplification base need i (T i a).toMul)) Z

def coordinate_encoderEnergy (T : RootFamily base (V := V))
    (i : ℕ) (Z : FinMatrix base need i) : ℝ :=
  coordinateUnitEnergy (dimensions base need) i (encoder base need T i) Z

theorem coordinate_coefficientMean_repeated (T : RootFamily base (V := V))
    (i : ℕ) (Y₀ : BaseMatrix base i) :
    coordinate_coefficientMean base need T i (reindexMatrix base need i (embed Y₀)) =
      𝔼 a : V i, rootEnergy (T i a).toMul Y₀ := by
  simp only [coordinate_coefficientMean, coordinateUnitEnergy_reindex,
    originalAmplification_energy]

theorem coordinate_encoderEnergy_repeated (T : RootFamily base (V := V))
    (i : ℕ) (Y₀ : BaseMatrix base i) :
    coordinate_encoderEnergy base need T i (reindexMatrix base need i (embed Y₀)) =
      𝔼 s : ExtraIndex need i, rootEnergy (T i (balancedLabel s)).toMul Y₀ := by
  rw [coordinate_encoderEnergy, encoder, coordinateUnitEnergy_reindex, encodedUnitary, blocks_energy]

theorem coordinate_encoder_mean_repeated (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (T : RootFamily base (V := V)) (i : ℕ) (Y₀ : BaseMatrix base i) :
    let Y := reindexMatrix base need i (embed (S := ExtraIndex need i) Y₀)
    coordinate_encoderEnergy base need T i Y ≤ 2 * coordinate_coefficientMean base need T i Y ∧
    coordinate_coefficientMean base need T i Y ≤ 2 * coordinate_encoderEnergy base need T i Y := by
  classical
  dsimp only
  rw [coordinate_encoderEnergy_repeated, coordinate_coefficientMean_repeated]
  have hCard' := (hCard i).trans (extraIndex_has_room need i)
  refine ⟨weighted_expect_upper balancedLabel (fun a => ?_) _ (fun a => rootEnergy_nonneg _ _),
    gravitate_to_encoder balancedLabel (fun a => ?_) _ (fun a => rootEnergy_nonneg _ _)⟩
  · simpa only [Fintype.card_fin] using (balancedLabel_frequency hCard' a).2
  · simpa only [Fintype.card_fin] using (balancedLabel_frequency hCard' a).1

theorem coordinate_coefficientMean_compare (T : RootFamily base (V := V))
    (i : ℕ) (X Y : FinMatrix base need i) :
    coordinate_coefficientMean base need T i X ≤
      2 * coordinate_coefficientMean base need T i Y + 8 * norm₂ (dimensions base need) i (X - Y) ^ 2 := by
  unfold coordinate_coefficientMean
  calc
    _ ≤ 𝔼 a : V i, (2 * coordinateUnitEnergy (dimensions base need) i
      (reindexUnit base need i (originalAmplification base need i (T i a).toMul)) Y +
      8 * norm₂ (dimensions base need) i (X - Y) ^ 2) :=
      Finset.expect_le_expect (fun a _ => coordinateUnitEnergy_compare _ _ _ _ _)
    _ = _ := by rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]

/-- A flexible residual form valid for any actual matrix and any repeated block. -/
theorem coordinate_encoder_mean_comparison_of_block
    (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (T : RootFamily base (V := V)) (i : ℕ) (X : FinMatrix base need i)
    (Y₀ : BaseMatrix base i) :
    let Y := reindexMatrix base need i (embed (S := ExtraIndex need i) Y₀)
    coordinate_encoderEnergy base need T i X ≤
      8 * coordinate_coefficientMean base need T i X + 40 * norm₂ (dimensions base need) i (X - Y) ^ 2 ∧
    coordinate_coefficientMean base need T i X ≤
      8 * coordinate_encoderEnergy base need T i X + 40 * norm₂ (dimensions base need) i (X - Y) ^ 2 := by
  let dim := dimensions base need
  let Y := reindexMatrix base need i (embed (S := ExtraIndex need i) Y₀)
  let E := coordinate_encoderEnergy base need T i
  let M := coordinate_coefficientMean base need T i
  let e := norm₂ dim i (X - Y) ^ 2
  change E X ≤ 8 * M X + 40 * e ∧ M X ≤ 8 * E X + 40 * e
  have hnorm : norm₂ dim i (Y - X) = norm₂ dim i (X - Y) := by
    simp only [norm₂, norm_sub_rev Y X]
  have hEx : E X ≤ 2 * E Y + 8 * e :=
    coordinateUnitEnergy_compare dim i _ X Y
  have hEy' : E Y ≤ 2 * E X + 8 * norm₂ dim i (Y - X) ^ 2 :=
    coordinateUnitEnergy_compare dim i (encoder base need T i) Y X
  rw [hnorm] at hEy'
  have hEy : E Y ≤ 2 * E X + 8 * e := hEy'
  have hMx : M X ≤ 2 * M Y + 8 * e := coordinate_coefficientMean_compare base need T i X Y
  have hMy' : M Y ≤ 2 * M X + 8 * norm₂ dim i (Y - X) ^ 2 :=
    coordinate_coefficientMean_compare base need T i Y X
  rw [hnorm] at hMy'
  have hMy : M Y ≤ 2 * M X + 8 * e := hMy'
  obtain ⟨hEY, hMY⟩ := coordinate_encoder_mean_repeated base need hCard T i Y₀
  change E Y ≤ 2 * M Y at hEY
  change M Y ≤ 2 * E Y at hMY
  constructor
  · linarith only [hEx, hEY, hMy]
  · linarith only [hMx, hMY, hEy]

theorem coordinate_encoder_mean_comparison
    (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (T : RootFamily base (V := V)) (X : BSeq (dimensions base need)) (i : ℕ) :
    let Z := X.val i
    coordinate_encoderEnergy base need T i Z ≤
      8 * coordinate_coefficientMean base need T i Z +
        40 * (432 : ℝ)^2 * coordinate_auxiliaryEnergy base need i Z ∧
    coordinate_coefficientMean base need T i Z ≤
      8 * coordinate_encoderEnergy base need T i Z +
        40 * (432 : ℝ)^2 * coordinate_auxiliaryEnergy base need i Z := by
  obtain ⟨Y₀,hY₀⟩ := localProjection_form base need X i
  have hY : (auxiliaryProjectionSeq base need X).val i = reindexMatrix base need i (embed Y₀) :=
    congrArg (reindexMatrix base need i) hY₀
  have hg := coordinate_auxiliary_gap base need X i
  rw [hY] at hg
  change _ ≤ (432 : ℝ)^2 * coordinate_auxiliaryEnergy base need i (X.val i) at hg
  obtain ⟨h₁, h₂⟩ := coordinate_encoder_mean_comparison_of_block base need hCard T i (X.val i) Y₀
  dsimp only at *
  constructor <;> linarith only [h₁, h₂, hg]

/-- The comparison also holds for an arbitrary matrix at a single coordinate,
without an operator-norm hypothesis. Use a bounded sequence supported there. -/
theorem coordinate_encoder_mean_any_matrix
    (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (T : RootFamily base (V := V)) (i : ℕ) (Z : FinMatrix base need i) :
    coordinate_encoderEnergy base need T i Z ≤
      8 * coordinate_coefficientMean base need T i Z +
        40 * (432 : ℝ)^2 * coordinate_auxiliaryEnergy base need i Z ∧
    coordinate_coefficientMean base need T i Z ≤
      8 * coordinate_encoderEnergy base need T i Z +
        40 * (432 : ℝ)^2 * coordinate_auxiliaryEnergy base need i Z := by
  let z : (j : ℕ) → FinMatrix base need j := fun j =>
    if h : j = i then h.symm ▸ Z else 0
  have hb : TracialMatrixQuotient.Bounded (dimensions base need) z := by
    refine ⟨‖Z‖, norm_nonneg _, fun j W => ?_⟩
    by_cases h : j = i
    · subst j
      simpa only [z, dite_eq_left rfl] using
        And.intro (frobenius_norm_mul Z W) ((frobenius_norm_mul W Z).trans_eq (mul_comm _ _))
    · simp only [z, dite_eq_right h, Matrix.zero_mul, Matrix.mul_zero, norm_zero]
      exact ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  let X : BSeq (dimensions base need) := ⟨z, hb⟩
  have hX : X.val i = Z := by simp only [X, z, dite_eq_left rfl]
  simpa only [hX] using coordinate_encoder_mean_comparison base need hCard T X i

end

end HaltingLCS.AuxiliaryGap
