module

public import Papers.LowTotalDegree.CompressionMass
public import Papers.LowTotalDegree.SpectralCut
import Mathlib.Tactic

/-!
# Bounding leakage in the agreement check

Each of the two leakage terms in the mass identity of `CompressionMass` is bounded by the
energy of the cut. This yields the section 4 estimate `0 ≤ m(W) - m(MW) ≤ e(W) + 2β`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset
open scoped ComplexOrder

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]

/-- The squared norm of one crossing block is half that of the commutator. -/
lemma hs_cross_eq_half_comm {P B : Matrix d d ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (hB : B.IsHermitian) :
    hs ((1 - P) * B * P) = hs (P * B - B * P) / 2 := by
  have h := hs_left_split hP hp (P * B - B * P)
  have hleft : P * (P * B - B * P) = P * B * (1 - P) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hp]
  have hright : (1 - P) * (P * B - B * P) = -((1 - P) * B * P) := by
    have hz : (1 - P) * P = 0 := by noncomm_ring [hp]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (1 - P) P B, hz, Matrix.zero_mul,
      zero_sub, ← Matrix.mul_assoc]
  have hcross : hs (P * B * (1 - P)) = hs ((1 - P) * B * P) := by
    rw [← hs_conjTranspose (P * B * (1 - P)), conjTranspose_mul, conjTranspose_mul,
      conjTranspose_sub, conjTranspose_one, hP.eq, hB.eq, Matrix.mul_assoc]
  rw [hleft, hright, hs_neg, hcross] at h
  linarith

namespace Setup

variable (S : Setup d ι)

/-- The crossing block of a sign projection has only its signed half-observable contribution. -/
lemma cross_Pj {P : Matrix d d ℂ} (hp : P * P = P) (i : ι) (f : Bool) :
    (1 - P) * S.Pj i f * P = (((sgn f / 2 : ℝ)) : ℂ) • ((1 - P) * S.B i * P) := by
  have hz : (1 - P) * P = 0 := by noncomm_ring [hp]
  simp only [Pj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hz, zero_add, smul_smul]
  congr 1
  push_cast
  ring

/-- Averaged left crossing blocks have exactly the unnormalized cut energy. -/
lemma sum_cross_Pj [Nonempty d] {P : Matrix d d ℂ} (hP : P.IsHermitian) (hp : P * P = P) :
    ∑ i, ∑ f, S.ν i * hs ((1 - P) * S.Pj i f * P) =
      Fintype.card d * S.energy (fun _ : Unit => P) := by
  classical
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hf (i : ι) : ∑ f, hs ((1 - P) * S.Pj i f * P) =
      hs (P * S.B i - S.B i * P) / 4 := by
    simp only [S.cross_Pj hp, hs_real_smul, Fintype.sum_bool, sgn]
    norm_num
    rw [hs_cross_eq_half_comm hP hp (S.B_herm i)]
    ring
  calc
    _ = (∑ i, S.ν i * hs (P * S.B i - S.B i * P)) / 4 := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hf]
      ring
    _ = _ := by
      rw [S.energy_single_raw]
      field_simp [hD.ne']

/-- The complement of an orthogonal projection gives its Hilbert–Schmidt contraction. -/
private lemma proj_contraction {P : Matrix d d ℂ} (hP : P.IsHermitian) (hp : P * P = P) :
    (1 - Pᴴ * P).PosSemidef := by
  rw [hP.eq, hp]
  have h := posSemidef_conjTranspose_mul_self (1 - P)
  have hq : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hp]
  rwa [conjTranspose_sub, conjTranspose_one, hP.eq, hq] at h

private lemma sum_sandwich_left_le {P Q : Matrix d d ℂ} {W : κ → Matrix d d ℂ}
    (hQ : (1 - Q * Qᴴ).PosSemidef) (hW : Adm W) (hwL : ∀ a, P * W a = W a) :
    (∑ a, hs ((1 - P) * (Q * W a * Q))) ≤ hs ((1 - P) * Q * P) := by
  have he (a : κ) :
      (1 - P) * (Q * W a * Q) = ((1 - P) * Q * P * W a) * Q := by
    rw [Matrix.mul_assoc ((1 - P) * Q) P (W a), hwL]
    simp only [Matrix.mul_assoc]
  simp only [he]
  exact (sum_le_sum fun a _ => hs_mul_right_le hQ ((1 - P) * Q * P * W a)).trans
    (sum_hs_mul_left_le hW.2 ((1 - P) * Q * P))

private lemma sum_sandwich_right_le {P Q : Matrix d d ℂ} {W : κ → Matrix d d ℂ}
    (hP : (1 - Pᴴ * P).PosSemidef) (hQ : (1 - Qᴴ * Q).PosSemidef)
    (hW : Adm W) (hwR : ∀ a, W a * P = W a) :
    (∑ a, hs (P * (Q * W a * Q) * (1 - P))) ≤ hs (P * Q * (1 - P)) := by
  have he (a : κ) : Q * W a * Q * (1 - P) = Q * (W a * (P * Q * (1 - P))) := by
    rw [← Matrix.mul_assoc (W a) (P * Q) (1 - P), ← Matrix.mul_assoc (W a) P Q, hwR]
    simp only [Matrix.mul_assoc]
  calc
    (∑ a, hs (P * (Q * W a * Q) * (1 - P))) ≤ ∑ a, hs ((Q * W a * Q) * (1 - P)) := by
      refine sum_le_sum fun a _ => ?_
      rw [Matrix.mul_assoc P (Q * W a * Q) (1 - P)]
      exact hs_mul_left_le hP ((Q * W a * Q) * (1 - P))
    _ ≤ ∑ a, hs (W a * (P * Q * (1 - P))) := by
      refine sum_le_sum fun a _ => ?_
      rw [he a]
      exact hs_mul_left_le hQ (W a * (P * Q * (1 - P)))
    _ ≤ _ := sum_hs_mul_right_le hW.1 (P * Q * (1 - P))

/-- Each of the two Hilbert–Schmidt leakage sums is at most D times the cut energy. -/
theorem CW_leakage [Nonempty d] {P : Matrix d d ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    {W : κ → Matrix d d ℂ} (hW : Adm W) (hsupp : ∀ a, P * W a * P = W a) :
    (∑ a, hs ((1 - P) * S.CW W a)) ≤ Fintype.card d * S.energy (fun _ : Unit => P) ∧
    (∑ a, hs (P * S.CW W a * (1 - P))) ≤ Fintype.card d * S.energy (fun _ : Unit => P) := by
  classical
  have hwL (a : κ) : P * W a = W a := by
    have he : P * W a = P * W a * P := by
      simpa only [← Matrix.mul_assoc, hp] using (congrArg (fun X => P * X) (hsupp a)).symm
    exact he.trans (hsupp a)
  have hwR (a : κ) : W a * P = W a := by
    have he : W a * P = P * (W a * P) := by
      simpa only [Matrix.mul_assoc, hp] using (congrArg (fun X => X * P) (hsupp a)).symm
    simpa only [← Matrix.mul_assoc, hsupp] using he
  have hL (i : ι) (f : Bool) :
      (∑ a, hs ((1 - P) * (S.Pj i f * W a * S.Pj i f))) ≤
        hs ((1 - P) * S.Pj i f * P) := by
    have hQ : (1 - S.Pj i f * (S.Pj i f)ᴴ).PosSemidef := by
      simpa only [S.Pj_herm] using S.Pj_contr i f
    exact sum_sandwich_left_le hQ hW hwL
  have hR (i : ι) (f : Bool) :
      (∑ a, hs (P * (S.Pj i f * W a * S.Pj i f) * (1 - P))) ≤
        hs ((1 - P) * S.Pj i f * P) := by
    let Q := S.Pj i f
    have hcross : hs (P * Q * (1 - P)) = hs ((1 - P) * Q * P) := by
      rw [← hs_conjTranspose (P * Q * (1 - P)), conjTranspose_mul, conjTranspose_mul,
        conjTranspose_sub, conjTranspose_one, hP.eq, show Qᴴ = Q from S.Pj_herm i f,
        Matrix.mul_assoc]
    exact (sum_sandwich_right_le (proj_contraction hP hp) (S.Pj_contr i f) hW hwR).trans_eq
      hcross
  rw [← S.sum_cross_Pj hP hp]
  constructor
  · simp only [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => sum_le_sum fun f _ => ?_
    simp only [CW, Matrix.mul_smul, hs_real_smul, Real.sq_sqrt (S.ν_nonneg _),
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hL i f) (S.ν_nonneg i)
  · simp only [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => sum_le_sum fun f _ => ?_
    simp only [CW, Matrix.mul_smul, Matrix.smul_mul, hs_real_smul, Real.sq_sqrt (S.ν_nonneg _),
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hR i f) (S.ν_nonneg i)

/-- **Section 4, `eq:mass`**, in unnormalized mass. Dividing by the cut rank gives the
paper's normalized version. -/
theorem lhs_compressed_CW_bounds [Nonempty d] {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hp : P * P = P) {W : κ → Matrix d d ℂ} (hW : Adm W)
    (hsupp : ∀ a, P * W a * P = W a) :
    0 ≤ lhs W - lhs (fun a => P * S.CW W a * P) ∧
    lhs W - lhs (fun a => P * S.CW W a * P) ≤
      Fintype.card d * (S.energy W + 2 * S.energy (fun _ : Unit => P)) := by
  have ⟨hL, hR⟩ := S.CW_leakage hP hp hW hsupp
  rw [S.lhs_compressed_CW_exact hP hp]
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (S.energy_nonneg W))
      (sum_nonneg fun _ _ => hs_nonneg _)) (sum_nonneg fun _ _ => hs_nonneg _)
  · linarith only [hL, hR]

end Setup

end Papers.LowTotalDegree.Joint
