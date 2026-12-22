module

public import Papers.LowTotalDegree.BCSHalting.ALTLocalPeeling
public import Papers.LowTotalDegree.BCSHalting.ALTAlmostExpanding
import Mathlib.Tactic

/-! ALT Lemma 4.2 up to scalar-gap conversion: rank-optimal removal in each
actual corner and aggregation of the ambient trace and energy costs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPeelAggregate

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTLowThreshold
open ALTSpectralRankTrace ALTTraceCoverage ALTGreedyClip ALTLocalPeeling ALTLowTransport
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k I : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype I] [Nonempty d]
local notation "M" => Matrix d d ℂ
local notation "τ" => normalizedTrace
local notation "E" => normalizedEnergy

omit [DecidableEq d] [Nonempty d] in
theorem zero_projection : IsProj (0 : M) := ⟨Matrix.conjTranspose_zero, Matrix.mul_zero _⟩

omit [DecidableEq d] [Nonempty d] in
theorem zero_trace : τ (0 : M) = 0 := by simp [normalizedTrace]

omit [Nonempty d] in
theorem zero_energy (U : k → unitary M) : E U 0 = 0 := by
  simp [normalizedEnergy, energy]

omit [DecidableEq d] in
theorem trace_pos (P : M) (hP : IsProj P) (h : P ≠ 0) : 0 < τ P := by
  classical
  exact div_pos (lt_of_lt_of_le zero_lt_one
    (ALTMaximalBadFamily.trace_ge_one ⟨hP.1, hP.2⟩ h)) (by positivity)

omit [DecidableEq d] [Nonempty d] in
theorem trace_times_card (P : M) (hP : IsProj P) :
    τ P = (P.rank : ℝ) / Fintype.card d := by
  change traceR P / Fintype.card d = _
  rw [rank_proj_trace P hP.1 hP.2]

omit [DecidableEq d] in
theorem trace_lt_rank_lt (P Q : M) (hP : IsProj P) (hQ : IsProj Q) (h : τ P < τ Q) :
    P.rank < Q.rank := by
  rw [trace_times_card P hP, trace_times_card Q hQ,
    div_lt_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

omit [DecidableEq d] in
theorem rank_half_iff (P Q : M) (hP : IsProj P) (hQ : IsProj Q) :
    2 * P.rank ≤ Q.rank ↔ 2 * τ P ≤ τ Q := by
  rw [trace_times_card P hP, trace_times_card Q hQ, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

def AlmostExpands (U : k → unitary M) (P : M) (κ ξ : ℝ) : Prop :=
  ∀ Q : M, IsProj Q → Q ≤ P → 2 * τ Q ≤ τ P → κ * τ Q - ξ ≤ E U Q

def CanRemove (U : k → unitary M) (P : M) (κ : ℝ) (F : M) : Prop :=
  IsProj F ∧ F ≤ P ∧ τ F < τ P / 4 ∧ E U F ≤ (κ / 16) * τ F

def LocallyExpands (U : k → unitary M) (P : M) (κ : ℝ) : Prop :=
  ∀ Q : M, IsProj Q → Q ≤ P → 2 * τ Q ≤ τ P →
    (κ / 16) * τ Q ≤ compressedEnergy U P Q

theorem no_first_crossing (U : k → unitary M) (P Y : M) (hP : IsProj P) (hY : IsProj Y)
    (hYP : Y ≤ P) (hU : ∀ j, (U j : M) * P = P * (U j : M)) (κ ξ : ℝ)
    (hκ : 0 < κ) (hξP : ξ ≤ κ * τ P / 16) (hP0 : P ≠ 0)
    (hExpand : AlmostExpands U P κ ξ) (hSize : τ Y < (5 / 8) * τ P)
    (hEnergy : E U Y ≤ (κ / 16) * τ Y) :
    τ Y < τ P / 4 := by
  by_contra! hB
  let Z := P - Y
  have hZ : IsProj Z := subproj P Y hP hY hYP
  have hZP : Z ≤ P := subproj_le P Y hY
  have hTZ : τ Z = τ P - τ Y := trace_sub P Y
  have hPOS : 0 < τ P := trace_pos P hP hP0
  have hE' : E U Y < 5 * κ * τ P / 128 := by
    have h := mul_lt_mul_of_pos_left hSize (by positivity : 0 < κ / 16)
    linarith only [hEnergy, h]
  have hLower (X : M) (hX : IsProj X) (hXP : X ≤ P) (hXsmall : 2 * τ X ≤ τ P)
      (hXbig : τ P / 4 ≤ τ X) : 3 * κ * τ P / 16 ≤ E U X := by
    have h := hExpand X hX hXP hXsmall
    have hh := mul_le_mul_of_nonneg_left hXbig hκ.le
    linarith only [h, hh, hξP]
  have hC : 3 * κ * τ P / 16 ≤ E U Y := by
    by_cases hy : 2 * τ Y ≤ τ P
    · exact hLower Y hY hYP hy hB
    · have hz' : 2 * τ Z ≤ τ P := by linarith only [hTZ, lt_of_not_ge hy]
      have hz'' : τ P / 4 ≤ τ Z := by linarith only [hTZ, hSize, hPOS]
      simpa only [Z, complementary_energy U P Y hU] using hLower Z hZ hZP hz' hz''
  have hp : 0 < κ * τ P := mul_pos hκ hPOS
  linarith only [hC, hE', hp]

set_option maxHeartbeats 900000 in
-- Rank and energy comparisons in a dependent corner.
theorem best_removal (U : k → unitary M) (P : M) (hP : IsProj P) (hP0 : P ≠ 0)
    (hU : ∀ j, (U j : M) * P = P * (U j : M))
    (κ ξ : ℝ) (hκ : 0 < κ) (hξ : 0 ≤ ξ) (hξP : ξ ≤ κ * τ P / 16)
    (hExpand : AlmostExpands U P κ ξ) :
    ∃ Z : M, IsProj Z ∧ Z ≤ P ∧ τ (P - Z) ≤ 2 * ξ / κ ∧
      E U Z ≤ ξ / 8 ∧ LocallyExpands U Z κ := by
  have hPpos := trace_pos P hP hP0
  have ex : ∃ F : M, CanRemove U P κ F := by
    refine ⟨0, zero_projection, hP.posSemidef.nonneg, ?_, ?_⟩
    · rw [zero_trace]
      positivity
    · rw [zero_energy, zero_trace, mul_zero]
  obtain ⟨F, hMin⟩ :=
    exists_minimalFor_of_wellFoundedLT (CanRemove U P κ) (fun F => (P - F).rank) ex
  obtain ⟨hF, hFP, hSize, hE⟩ := hMin.prop
  let Z := P - F
  have hZ : IsProj Z := subproj P F hP hF hFP
  have hZP : Z ≤ P := subproj_le P F hF
  have hEZ : E U Z = E U F := complementary_energy U P F hU
  have hZT : τ Z = τ P - τ F := trace_sub P F
  have hFL := hExpand F hF hFP (by linarith only [hSize, hPpos])
  have hBudget : κ * τ F ≤ 2 * ξ := by linarith only [hFL, hE, hξ]
  have hSmall : τ F ≤ 2 * ξ / κ := (le_div_iff₀ hκ).mpr (by linarith only [hBudget])
  have hEZ' : E U Z ≤ ξ / 8 := by linarith only [hEZ, hE, hBudget]
  refine ⟨Z, hZ, hZP, ?_, hEZ', ?_⟩
  · change τ (P - (P - F)) ≤ _
    rwa [sub_sub_cancel]
  · intro q hq hqZ hHalf
    by_contra! hBad
    have hq0 : q ≠ 0 := by
      intro he
      subst q
      simp [zero_trace, compressedEnergy, ALTResolventAlgebra.commutator] at hBad
    have hqT := trace_pos q hq hq0
    obtain ⟨hY, hYP, hEY⟩ := peel_step U P F q hP hF hq hFP hqZ hU
    let Y := F + q
    have hYT : τ Y = τ F + τ q := trace_add F q
    have hYE : E U Y ≤ (κ / 16) * τ Y := by
      change E U Y ≤ E U F + compressedEnergy U Z q at hEY
      rw [hYT]
      linarith only [hEY, hE, hBad]
    have hYSize : τ Y < (5 / 8) * τ P := by linarith only [hYT, hHalf, hZT, hSize]
    have hYsm := no_first_crossing U P Y hP hY hYP hU κ ξ hκ hξP hP0 hExpand hYSize hYE
    have hW : τ (P - Y) < τ Z := by
      rw [ALTGreedyClip.trace_sub, hZT, hYT]
      linarith only [hqT]
    exact hMin.not_prop_of_lt (j := Y)
      (trace_lt_rank_lt (P - Y) Z (subproj P Y hP hY hYP) hZ hW) ⟨hY, hYP, hYsm, hYE⟩

theorem peel_or_discard (U : k → unitary M) (P : M) (hP : IsProj P)
    (hU : ∀ j, (U j : M) * P = P * (U j : M))
    (κ ξ : ℝ) (hκ : 0 < κ) (hξ : 0 ≤ ξ) (hExpand : AlmostExpands U P κ ξ) :
    ∃ Z : M, IsProj Z ∧ Z ≤ P ∧ τ (P - Z) ≤ 16 * ξ / κ ∧
      E U Z ≤ ξ / 8 ∧ LocallyExpands U Z κ := by
  by_cases h : P ≠ 0 ∧ ξ ≤ κ * τ P / 16
  · obtain ⟨Z, hZ, hZP, hT, hE, hLoc⟩ := best_removal U P hP h.1 hU κ ξ hκ hξ h.2 hExpand
    refine ⟨Z, hZ, hZP, hT.trans (div_le_div_of_nonneg_right ?_ hκ.le), hE, hLoc⟩
    linarith only [hξ]
  · refine ⟨0, zero_projection, hP.posSemidef.nonneg, ?_, ?_, ?_⟩
    · rw [sub_zero, le_div_iff₀ hκ]
      by_cases h0 : P = 0
      · rw [h0, zero_trace, zero_mul]
        positivity
      · have hlt : κ * τ P / 16 < ξ := lt_of_not_ge fun hh => h ⟨h0, hh⟩
        linarith only [hlt]
    · rw [zero_energy]
      positivity
    · intro Q hQ hQ0 _
      have he : Q = 0 := le_antisymm hQ0 hQ.posSemidef.nonneg
      subst Q
      simp [zero_trace, compressedEnergy, ALTResolventAlgebra.commutator]

omit [DecidableEq d] [Nonempty d] in
theorem trace_sum_family (P : I → M) : τ (∑ i, P i) = ∑ i, τ (P i) := by
  simp only [normalizedTrace, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]

theorem aggregate_retained_corners (U : k → unitary M) (P : I → M)
    (hP : ∀ i, IsProj (P i)) (hO : ∀ i j, i ≠ j → P i * P j = 0)
    (hU : ∀ j i, (U j : M) * P i = P i * (U j : M))
    (κ : ℝ) (hκ : 0 < κ) (ξ : I → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hE : ∀ i, AlmostExpands U (P i) κ (ξ i)) :
    ∃ Z : I → M, (∀ i, IsProj (Z i) ∧ Z i ≤ P i ∧ LocallyExpands U (Z i) κ) ∧
      (∀ i j, i ≠ j → Z i * Z j = 0) ∧
      (∑ i, E U (Z i)) ≤ (∑ i, ξ i) / 8 ∧
      τ (1 - ∑ i, Z i) ≤ τ (1 - ∑ i, P i) + 16 * (∑ i, ξ i) / κ := by
  choose Z hz using fun i : I =>
    peel_or_discard U (P i) (hP i) (fun j => hU j i) κ (ξ i) hκ (hξ i) (hE i)
  have hZ (i : I) := (hz i).1
  have hZP (i : I) := (hz i).2.1
  have hOrth (i j : I) (hij : i ≠ j) : Z i * Z j = 0 := by
    calc
      _ = Z i * (P i * P j) * Z j := by
        rw [← Matrix.mul_assoc (Z i) (P i), support_right _ _ (hP i) (hZ i) (hZP i),
          Matrix.mul_assoc, support_left _ _ (hP j) (hZ j) (hZP j)]
      _ = _ := by rw [hO i j hij, Matrix.mul_zero, Matrix.zero_mul]
  have hBound : (∑ i, τ (P i - Z i)) ≤ 16 * (∑ i, ξ i) / κ := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (hz i).2.2.1
  have hEnergy : (∑ i, E U (Z i)) ≤ (∑ i, ξ i) / 8 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (hz i).2.2.2.1
  refine ⟨Z, fun i => ⟨hZ i, hZP i, (hz i).2.2.2.2⟩, hOrth, hEnergy, ?_⟩
  have he : τ (1 - ∑ i, Z i) = τ (1 - ∑ i, P i) + ∑ i, τ (P i - Z i) := by
    simp only [ALTGreedyClip.trace_sub, trace_sum_family, Finset.sum_sub_distrib]
    ring
  rw [he]
  linarith only [hBound]

set_option maxHeartbeats 900000 in
-- The greedy, repaired and retained families are transported without reindexing.
theorem actual_retained_families [Nonempty k] (U : k → unitary M) (R : M)
    (κ α η : ℝ) (m : ℕ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (K : ALTGreedyCorrection.CorrectedFamily U R κ α η m) :
    let Q := fun i => (K.partialIsometries i)ᴴ * K.partialIsometries i
    ∃ W : k → unitary M, ∃ ξ : Fin m → ℝ, ∃ Z : Fin m → M,
      (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) ≤
        38400 * (Fintype.card k : ℝ) * η ^ 2 ∧
      (∑ i, ξ i) ≤ 86400 * η ^ 2 + 6 * (κ / 512)⁻¹ ^ 2 * η ∧
      (∀ i, IsProj (Z i) ∧ Z i ≤ Q i ∧ LocallyExpands W (Z i) (κ / 1024)) ∧
      (∀ i j, i ≠ j → Z i * Z j = 0) ∧
      (∑ i, E W (Z i)) ≤ (∑ i, ξ i) / 8 ∧
      τ (1 - ∑ i, Z i) ≤ 12 * η + 16 * (∑ i, ξ i) / (κ / 1024) := by
  let Q := fun i => (K.partialIsometries i)ᴴ * K.partialIsometries i
  have hQ (i : Fin m) : IsProj (Q i) := (K.projections i).1
  obtain ⟨W, ξ, hW, hEdit, hξ, hSum, hLocal⟩ :=
    ALTAlmostExpanding.actual_almost_expanding U R κ α η m hκ hκ' K
  have hW' (j : k) (i : Fin m) : (W j : M) * Q i = Q i * (W j : M) :=
    hW j (Fin.succ i)
  have hE (i : Fin m) : AlmostExpands W (Q i) (κ / 1024) (ξ i) := by
    intro X hX hXQ hHalf
    exact hLocal i X hX hXQ ((rank_half_iff X (Q i) hX (hQ i)).mpr hHalf)
  obtain ⟨Z, hZ, hO, hE', hT⟩ :=
    aggregate_retained_corners W Q hQ K.orthogonal hW' (κ / 1024) (by positivity) ξ hξ hE
  refine ⟨W, ξ, Z, hEdit, hSum, hZ, hO, hE', hT.trans ?_⟩
  have hD : τ (1 - ∑ i, Q i) ≤ 12 * η := K.deficit
  exact add_le_add hD le_rfl


end Papers.LowTotalDegree.BCSHalting.ALTPeelAggregate
