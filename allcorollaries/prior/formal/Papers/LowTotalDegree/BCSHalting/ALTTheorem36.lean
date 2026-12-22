module

public import Papers.LowTotalDegree.BCSHalting.ALTTheorem33
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem35
import Mathlib.Tactic

/-! The actual finite correction step of ALT Proposition 3.6, combining
resolvent coverage with the rectangular covering-family theorem. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTheorem36

open Matrix Round ALTTraceCoverage ALTNormalizedCoarea ALTResolventCoverage
open ALTResolventBoundarySymmetry ALTSpectralRankTrace ALTTheorem33 ALTTheorem35
open scoped MatrixOrder ComplexOrder

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [Nonempty n] [Nonempty k]

local notation "Mat" => Matrix n n ℂ

omit [DecidableEq n] [Nonempty n] in
theorem proj_trace_mono (P Q : Mat) (hPQ : P ≤ Q) :
    traceR P ≤ traceR Q := by
  have h := Complex.nonneg_iff.mp (Matrix.le_iff.mp hPQ).trace_nonneg
  simp only [Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h.1

omit [DecidableEq n] [Nonempty n] in
theorem proj_rank_mono (P Q : Mat) (hP : IsProj P) (hQ : IsProj Q)
    (hPQ : P ≤ Q) : P.rank ≤ Q.rank := by
  classical
  have h := proj_trace_mono P Q hPQ
  rw [← rank_proj_trace _ hP.1 hP.2, ← rank_proj_trace _ hQ.1 hQ.2] at h
  exact_mod_cast h

omit [Nonempty n] in
theorem lowCount_mono (S : Mat) (hS : S.PosSemidef) {a b : ℝ} (h : a ≤ b) :
    lowCount S hS a ≤ lowCount S hS b := by
  unfold lowCount
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : hS.isHermitian.eigenvalues i ≤ a
  · simp [hi, hi.trans h]
  · simp only [ite_eq_right hi]
    split <;> norm_num

theorem correction (U : k → unitary Mat) (F : ℕ → Mat)
    (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i) (m : ℕ)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 8)
    (hTrace : (∑ i : Fin (m + 1), normalizedTrace (F i.val)) ≤ 3)
    (hEnergy : (∑ i : Fin (m + 1), normalizedEnergy U (F i.val)) ≤
      Real.exp (-η⁻¹ ^ 4))
    (hCoverage : traceR (F 0) +
      lowCount (prefixSum F (m + 1)) (prefixSum_pos F hF (m + 1)) η ≤ η * Fintype.card n) :
    ∃ V : Fin m → Mat,
      (∀ i, IsProj ((V i)ᴴ * V i) ∧ IsProj (V i * (V i)ᴴ)) ∧
      (∀ i l, i ≠ l → ((V i)ᴴ * V i) * ((V l)ᴴ * V l) = 0) ∧
      (∀ i, ((V i)ᴴ * V i).rank ≤ (F (i.val + 1)).rank) ∧
      (∑ i, normalizedEnergy U (V i)) ≤ 1200 * η ^ 2 ∧
      (∑ i, normalizedTrace
        (prefixSum F (i.val + 1) * prefixSum F (i.val + 1) * (V i * (V i)ᴴ))) ≤ 3 * η ∧
      normalizedTrace (1 - ∑ i, (V i)ᴴ * V i) ≤ 12 * η := by
  let L : ℝ := η⁻¹ ^ 4 / 16
  let γ : ℝ := Real.exp (-L)
  have hη₁ : 8 ≤ η⁻¹ := (le_inv_comm₀ (by norm_num) hη).mpr (by norm_num; exact hη')
  have hL : 256 ≤ L := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (8 : ℝ)) hη₁ 4
    dsimp [L]
    linarith
  have hL₀ : 0 < L := by linarith
  have hγ : 0 < γ := Real.exp_pos _
  have hγ₁ : γ ≤ η := by
    have he : γ = (Real.exp L)⁻¹ := Real.exp_neg _
    have hx : L ≤ Real.exp L := (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans
      (by simpa only [add_comm] using Real.add_one_le_exp L)
    rw [he, inv_le_comm₀ (Real.exp_pos L) hη]
    refine le_trans ?_ hx
    have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (8 : ℝ)) hη₁ 3
    dsimp [L]
    have hh₁ : (16 : ℝ) ≤ η⁻¹ ^ 3 := by linarith only [hh]
    have hh₂ := mul_le_mul_of_nonneg_left hh₁ (inv_nonneg.mpr hη.le)
    nlinarith only [hh₂]
  have hγ₂ : γ ≤ 1 / 4 := hγ₁.trans (by linarith)
  have hPow : γ ^ 16 = Real.exp (-η⁻¹ ^ 4) := by
    unfold γ
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [L]
    ring
  have hLexp : 73 * γ ^ 2 ≤ Real.exp (-L) := by
    have he : 73 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hg : Real.exp L * γ = 1 := by
      unfold γ
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    change 73 * γ ^ 2 ≤ γ
    calc
      _ = γ * (73 * γ) := by ring
      _ ≤ γ * (Real.exp L * γ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hγ.le) hγ.le
      _ = _ := by rw [hg, mul_one]
  obtain ⟨q, hqsum, hqPr, hRank, hEng, hOverlap, hDef⟩ :=
    resolvent_family_improvement U F hF hF₂ m γ hγ hγ₂ hTrace (hPow.symm ▸ hEnergy)
  have hq (i : Fin m) : IsProj (q i) := hqPr i
  have hd : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hTraceQ : (∑ i, normalizedTrace (q i)) ≤ 3 := by
    have hFtr : (∑ i : Fin m, normalizedTrace (F (i.val + 1))) ≤ 3 := by
      rw [Fin.sum_univ_succ] at hTrace
      refine (le_add_of_nonneg_left ?_).trans hTrace
      exact div_nonneg (Complex.nonneg_iff.mp (hF 0).trace_nonneg).1 hd.le
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans hFtr
    unfold normalizedTrace
    change traceR (q i) / _ ≤ traceR (F (i.val + 1)) / _
    rw [← rank_proj_trace _ (hq i).1 (hq i).2,
      ← rank_proj_trace _ (hF _).isHermitian (hF₂ _)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hRank i) hd.le
  have hL₁ : 32 ≤ L := by linarith
  obtain ⟨V, hV, hOrt, hVE, _, hVC⟩ :=
    correct_small_cover U q hq hTraceQ L hL₁ (hEng.trans hLexp) hqsum
  have hSqrt : √L = η⁻¹ ^ 2 / 4 := by
    rw [show L = (η⁻¹ ^ 2 / 4) ^ 2 by dsimp [L]; ring]
    exact Real.sqrt_sq (by positivity)
  have hVC' : deficit hqsum / Fintype.card n ≤ 8 * η := by
    have hLow := lowCount_mono _ (prefixSum_pos F hF (m + 1)) hγ₁
    refine (div_le_iff₀ hd).mpr (hDef.trans ?_)
    nlinarith only [hCoverage, hLow, mul_le_mul_of_nonneg_right hγ₁ hd.le]
  refine ⟨V, fun i => ⟨(hV i).1, (hV i).2.1⟩, hOrt, ?_, ?_, ?_, ?_⟩
  · intro i
    have hEq : ((V i)ᴴ * V i).rank = (V i * (V i)ᴴ).rank := by
      have he : (((V i)ᴴ * V i).rank : ℝ) = ((V i * (V i)ᴴ).rank : ℝ) := by
        rw [rank_proj_trace _ (hV i).1.1 (hV i).1.2,
          rank_proj_trace _ (hV i).2.1.1 (hV i).2.1.2]
        exact congrArg Complex.re (Matrix.trace_mul_comm _ _)
      exact_mod_cast he
    exact hEq.trans_le ((proj_rank_mono _ _ (hV i).2.1 (hq i) (hV i).2.2).trans (hRank i))
  · refine hVE.trans_eq ?_
    rw [hSqrt]
    field_simp [hη.ne']
    norm_num
  · refine (Finset.sum_le_sum (fun i _ => ?_)).trans (hOverlap.trans ?_)
    · apply div_le_div_of_nonneg_right _ hd.le
      have hS := prefixSum_pos F hF (i.val + 1)
      have hp := Matrix.posSemidef_conjTranspose_mul_self (prefixSum F (i.val + 1))
      rw [hS.isHermitian.eq] at hp
      exact traceR_left_mono _ _ _ hp (hV i).2.2
    · gcongr
  · refine hVC.trans ?_
    have he : (8 : ℝ) / √L = 32 * η ^ 2 := by
      rw [hSqrt]
      field_simp [hη.ne']
      norm_num
    rw [he]
    nlinarith only [hVC', mul_le_mul_of_nonneg_left hη' hη.le]

end Papers.LowTotalDegree.BCSHalting.ALTTheorem36
