module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchedPolarChoice
public import Papers.LowTotalDegree.BCSHalting.ALTStretchRectBlocks
import Mathlib.Tactic

/-! ALT Lemma 3.4 for rectangular partial isometries. The input dimension
is the normalization; the range dimension is at most three times it. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTheorem34

open Matrix Round ALTPartitionStretch ALTPartitionRound ALTTraceCoverage ALTStretchTrace
open ALTStretchedPolarChoice ALTTheorem34Square ALTStretchRectBlocks ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {h k j s : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]
  [Fintype j] [Fintype s]

local notation "S" => Matrix (h ⊕ k) (h ⊕ k) ℂ
local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "A" => Matrix k h ℂ

def intertwining (U : s → unitary H) (V : s → unitary K) (Y : A) : ℝ :=
  (∑ i, ‖(V i : K) * Y - Y * (U i : H)‖ ^ 2) /
    (4 * Fintype.card s * Fintype.card h)

theorem defect_embedding (U : unitary H) (V : unitary K) (X : A) :
    ‖(diagonalUnitary (1 : unitary H) V : S) * embed X -
      embed X * (diagonalUnitary U (1 : unitary K) : S)‖ =
      ‖(V : K) * X - X * (U : H)‖ := by
  rw [diag_mul_embed, embed_mul_diag, ← embed_sub, embed_hs]

omit [DecidableEq h] [DecidableEq k] in
theorem square_rectangle_trace (X : A) : ‖X‖ ^ 2 = traceR (Xᴴ * X) := by
  classical
  rw [← embed_hs X, frobenius_sq_trace]
  change traceR ((embed X)ᴴ * embed X) = _
  rw [embed_source]
  simp [traceR, blockLeft, Matrix.trace, Fintype.sum_sum_type]

theorem orthogonalize [Nonempty h] [Nonempty s] (t : ℝ) (ht : 1 ≤ t)
    (hd : Fintype.card k ≤ 3 * Fintype.card h)
    (U : s → unitary H) (V : s → unitary K) (E : j → K) (hE : Partition E)
    (hCom : ∀ l i, (V l : K) * E i = E i * (V l : K))
    (Y : A) (hY : IsProj (Yᴴ * Y)) :
    ∃ Z : A, Zᴴ * Z = Yᴴ * Y ∧ (∀ i, E i * (Z * Zᴴ) = (Z * Zᴴ) * E i) ∧
      intertwining U V Z ≤ 2 * Real.exp (4 * t) * intertwining U V Y +
        32 / Real.sqrt t := by
  let P : H := Yᴴ * Y
  let ES : Unit ⊕ j → S := paddedPartition E
  have hYS : (embed Y)ᴴ * embed Y = blockLeft (k := k) P := embed_source Y
  have hPS := blockLeft_proj (k := k) P hY
  have ht' : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨J, hJ, hJP, hSmall, hSupport, hDef⟩ :=
    exists_stretched_polar t ht' ES (paddedPartition_isPartition E hE)
      (blockLeft P) (embed Y) hYS hPS.2
  have hL : blockRight (1 : K) * J = J := by
    apply hSupport
    · simp [blockRight, embed, Matrix.fromBlocks_multiply]
    · intro i
      cases i <;> simp [ES, paddedPartition, blockRight, blockLeft, Matrix.fromBlocks_multiply]
  obtain ⟨W, hW⟩ := same_corner J P hJP hL
  have hWP : Wᴴ * W = P := by
    rw [hW, embed_source] at hJ
    exact congrArg Matrix.toBlocks₁₁ hJ
  have hSmallR : (∑ i, leakage (E i) (W * Wᴴ)) ≤
      ((Fintype.card (h ⊕ k) : ℝ) / 2 + 1) / (2 * t) := by
    simpa only [ES, hW, embed_range, padded_leakage] using hSmall
  obtain ⟨Z, hZ, hZE, hNear⟩ := round_partial_isometry P W hWP hY.2 E hE
  have hNear' : ‖W - Z‖ ^ 2 ≤ ((Fintype.card (h ⊕ k) : ℝ) / 2 + 1) / t := by
    rw [square_rectangle_trace]
    refine hNear.trans ((mul_le_mul_of_nonneg_left hSmallR (by norm_num)).trans_eq ?_)
    field_simp
  have hPoint (l : s) :
      ‖(V l : K) * Z - Z * (U l : H)‖ ^ 2 ≤
        2 * Real.exp (4 * t) * ‖(V l : K) * Y - Y * (U l : H)‖ ^ 2 +
        8 * (((Fintype.card (h ⊕ k) : ℝ) / 2 + 1) / t) := by
    have hV (i : Unit ⊕ j) :
        (diagonalUnitary (1 : unitary H) (V l) : S) * ES i =
          ES i * (diagonalUnitary (1 : unitary H) (V l) : S) := by
      cases i with
      | inl i =>
        simp [ES, paddedPartition, diagonalUnitary, blockLeft,
          Matrix.fromBlocks_multiply]
      | inr i =>
        simp [ES, paddedPartition, diagonalUnitary, blockRight,
          Matrix.fromBlocks_multiply, hCom l i]
    have hh := hDef (diagonalUnitary (U l) (1 : unitary K))
      (diagonalUnitary (1 : unitary H) (V l)) hV
    rw [hW, defect_embedding, defect_embedding] at hh
    have hh' := perturb_defect (embed W) (embed Z) (diagonalUnitary (U l) (1 : unitary K))
      (diagonalUnitary (1 : unitary H) (V l))
    rw [defect_embedding, defect_embedding, ← embed_sub, embed_hs] at hh'
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hh'.trans (add_le_add hh le_rfl)) 2
    rw [show Real.exp (4 * t) = Real.exp (2 * t) ^ 2 by
      rw [pow_two, ← Real.exp_add]; congr 1; ring]
    nlinarith [sq_nonneg (Real.exp (2 * t) * ‖(V l : K) * Y - Y * (U l : H)‖ -
      2 * ‖W - Z‖)]
  refine ⟨Z, hZ, hZE, ?_⟩
  unfold intertwining
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hPoint l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  have hh : 0 < (Fintype.card h : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS : 0 < (Fintype.card s : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum := div_le_div_of_nonneg_right hs (by positivity :
    0 ≤ (4 : ℝ) * Fintype.card s * Fintype.card h)
  rw [add_div, mul_div_assoc] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have hN : (Fintype.card (h ⊕ k) : ℝ) / 2 + 1 ≤ 3 * Fintype.card h := by
    have hK : (Fintype.card k : ℝ) ≤ 3 * Fintype.card h := by exact_mod_cast hd
    have hh₁ : 1 ≤ (Fintype.card h : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_sum, Nat.cast_add]
    linarith
  let N : ℝ := (Fintype.card (h ⊕ k) : ℝ) / 2 + 1
  have hScaled :
      (Fintype.card s : ℝ) * (8 * (N / t)) /
          (4 * Fintype.card s * Fintype.card h) ≤ 6 / t := by
    rw [show (Fintype.card s : ℝ) * (8 * (N / t)) /
        (4 * Fintype.card s * Fintype.card h) = (2 * N / Fintype.card h) / t by
      field_simp [hh.ne', hS.ne', ht'.ne']
      ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hh).mpr (by dsimp [N]; linarith)) ht'.le
  have htS : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  have hTS : Real.sqrt t ≤ t := by
    nlinarith [Real.sq_sqrt ht'.le, Real.sqrt_nonneg t]
  have hBound : 6 / t ≤ 32 / Real.sqrt t :=
    (div_le_div_of_nonneg_left (by norm_num) htS hTS).trans
      (div_le_div_of_nonneg_right (by norm_num) htS.le)
  convert hScaled.trans hBound using 1
  dsimp [N]
  ring

end Papers.LowTotalDegree.BCSHalting.ALTTheorem34
