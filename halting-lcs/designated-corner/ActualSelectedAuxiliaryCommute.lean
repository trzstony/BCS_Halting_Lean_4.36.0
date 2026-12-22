import ActualSelectedRelativeCommutant

set_option autoImplicit false

/-! Exact original commutation survives the selected polar corner with
its own normalized trace. In particular this applies to the actual
auxiliary tensor factor and every original additive root section. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open Matrix Filter
open CornerWordTransport CornerBasisTransfer CornerCoordinateMatrix
open SlofstraSixRows EffectiveConjugationError TracialMatrixQuotient
open scoped Matrix.Norms.Frobenius ComplexOrder Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M₀" => Matrix I I ℂ

theorem corner_pair_product_error (Q : M₀) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U W : unitary M₀) (v w : CornerUnitary Q) :
    ‖(U : M₀) * (W : M₀) * Q - v.val * w.val‖ ≤
      ‖(U : M₀) * Q - v.val‖ + ‖(W : M₀) * Q - w.val‖ := by
  have hc : (1 - Q).PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (1 - Q : M₀))
    have he : (1 - Q : M₀)ᴴ * (1 - Q) = 1 - Q := by
      simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
    rwa [he] at h
  have hw : (1 - w.val * w.valᴴ).PosSemidef := by rwa [w.cogram]
  have he : (U : M₀) * (W : M₀) * Q - v.val * w.val =
      (U : M₀) * ((W : M₀) * Q - w.val) + ((U : M₀) * Q - v.val) * w.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (U : M₀) Q w.val, w.left]
    rw [Matrix.mul_assoc (U : M₀) (W : M₀) Q]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by
    rw [frobenius_unitary_mul]
    linarith only [right_contraction w.val (((U : M₀) * Q) - v.val) hw])

theorem corner_pair_commutator_error (Q : M₀) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U W : unitary M₀) (h : Commute U W) (v w : CornerUnitary Q) :
    ‖v.val * w.val - w.val * v.val‖ ≤
      2 * (‖(U : M₀) * Q - v.val‖ + ‖(W : M₀) * Q - w.val‖) := by
  have h₁ := corner_pair_product_error Q hQ hQQ U W v w
  have h₂ := corner_pair_product_error Q hQ hQQ W U w v
  let Z : M₀ := (U : M₀) * (W : M₀) * Q
  have hEq : (W : M₀) * (U : M₀) * Q = Z := by
    have he := congrArg Subtype.val h.eq
    change (U : M₀) * (W : M₀) = (W : M₀) * (U : M₀) at he
    unfold Z
    rw [he]
  rw [hEq, norm_sub_rev] at h₂
  change ‖Z - v.val * w.val‖ ≤ _ at h₁
  rw [norm_sub_rev] at h₁
  calc
    _ = ‖(v.val * w.val - Z) + (Z - w.val * v.val)‖ := congrArg norm (by abel)
    _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_sub_rev Z]; linarith only [h₁,h₂])

section Sequence

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {Q : ∀ i, Matrix (I i) (I i) ℂ} (B : ∀ i, CornerCoordinates (Q i))
variable (l : Filter ℕ)
variable (U W : ∀ i, unitary (Matrix (I i) (I i) ℂ))
variable (v w : ∀ i, CornerUnitary (Q i))
local notation "d'" => (fun i : ℕ => rank (B i))

theorem commuting_original_sections_commute_in_corner
    (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i * Q i = Q i)
    (hComm : ∀ᶠ i in l, Commute (U i) (W i))
    (hU : Tendsto (fun i => ‖(U i : Matrix (I i) (I i) ℂ) * Q i - (v i).val‖ /
      Real.sqrt (Q i).trace.re) l (𝓝 0))
    (hW : Tendsto (fun i => ‖(W i : Matrix (I i) (I i) ℂ) * Q i - (w i).val‖ /
      Real.sqrt (Q i).trace.re) l (𝓝 0)) :
    Commute (TracialUnitaryQuotient.q l d' (fun i => cornerUnitary (B i) (v i)))
      (TracialUnitaryQuotient.q l d' (fun i => cornerUnitary (B i) (w i))) := by
  change (TracialUnitaryQuotient.q l d' _ * TracialUnitaryQuotient.q l d' _ =
    TracialUnitaryQuotient.q l d' _ * TracialUnitaryQuotient.q l d' _)
  rw [← map_mul, ← map_mul, TracialUnitaryQuotient.q_eq_iff]
  have ht := (hU.add hW).const_mul 2
  simp only [add_zero,mul_zero] at ht
  refine tendsto_const_nhds.squeeze' ht ?_ ?_
  · exact Eventually.of_forall fun _ => by unfold hsDistance; positivity
  · filter_upwards [hComm] with i hi
    change hsDistance (cornerUnitary (B i) (v i) * cornerUnitary (B i) (w i))
      (cornerUnitary (B i) (w i) * cornerUnitary (B i) (v i)) ≤ _
    rw [← unitary_product (B i), ← unitary_product (B i)]
    let P := product (v i) (w i)
    let R := product (w i) (v i)
    change hsDistance (cornerUnitary (B i) P) (cornerUnitary (B i) R) ≤ _
    have hL : Q i * (P.val - R.val) = P.val - R.val := by
      rw [Matrix.mul_sub, P.left, R.left]
    have hR : (P.val - R.val) * Q i = P.val - R.val := by
      rw [Matrix.sub_mul, P.right, R.right]
    rw [hsDistance, Fintype.card_fin, ← coords_unitary, ← coords_unitary, ← coords_sub,
      coords_norm (B i) _ hL hR]
    have hh := div_le_div_of_nonneg_right
      (corner_pair_commutator_error (Q i) (hQ i) (hQQ i) (U i) (W i) hi (v i) (w i))
      (Real.sqrt_nonneg (Q i).trace.re)
    simpa only [P,R,CornerWordTransport.product,mul_div_assoc,add_div] using hh


/-- Polar factors may differ at finite coordinates. Agreement with the
same ambient column up to vanishing errors identifies their exact
classes in the actual normalized corner. -/
theorem polar_choices_identical_in_selected_quotient
    (hV : Tendsto (fun i => ‖(U i : Matrix (I i) (I i) ℂ) * Q i - (v i).val‖ /
      Real.sqrt (Q i).trace.re) l (𝓝 0))
    (hW : Tendsto (fun i => ‖(U i : Matrix (I i) (I i) ℂ) * Q i - (w i).val‖ /
      Real.sqrt (Q i).trace.re) l (𝓝 0)) :
    TracialUnitaryQuotient.q l d' (fun i => cornerUnitary (B i) (v i)) =
      TracialUnitaryQuotient.q l d' (fun i => cornerUnitary (B i) (w i)) := by
  apply (TracialUnitaryQuotient.q_eq_iff l d' _ _).mpr
  have ht := hV.add hW
  simp only [add_zero] at ht
  refine tendsto_const_nhds.squeeze ht ?_ ?_
  · exact fun _ => by unfold hsDistance; positivity
  · intro i
    let Z : Matrix (I i) (I i) ℂ := (U i : Matrix (I i) (I i) ℂ) * Q i
    have hL : Q i * ((v i).val - (w i).val) = (v i).val - (w i).val := by
      rw [Matrix.mul_sub, (v i).left, (w i).left]
    have hR : ((v i).val - (w i).val) * Q i = (v i).val - (w i).val := by
      rw [Matrix.sub_mul, (v i).right, (w i).right]
    change hsDistance (cornerUnitary (B i) (v i)) (cornerUnitary (B i) (w i)) ≤ _
    rw [hsDistance, Fintype.card_fin, ← coords_unitary, ← coords_unitary, ← coords_sub,
      coords_norm (B i) _ hL hR]
    change ‖(v i).val - (w i).val‖ / Real.sqrt (Q i).trace.re ≤
      ‖Z - (v i).val‖ / Real.sqrt (Q i).trace.re + ‖Z - (w i).val‖ / Real.sqrt (Q i).trace.re
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have he : (v i).val - (w i).val = (Z - (w i).val) - (Z - (v i).val) := by abel
    rw [he, add_comm]
    exact norm_sub_le _ _

end Sequence
end
end HaltingLCS.ActualSelectedBlock
