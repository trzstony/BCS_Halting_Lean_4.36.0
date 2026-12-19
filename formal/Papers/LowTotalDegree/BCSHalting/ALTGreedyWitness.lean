module

public import Papers.LowTotalDegree.BCSHalting.ALTLowTransport
public import Papers.LowTotalDegree.BCSHalting.ALTGreedyMatrixChain
import Mathlib.Order.Minimal
import Mathlib.Tactic

/-! Rank-minimal witness selection and terminal expansion for the actual
ALT greedy sum. The improvement premise is the coordinate conclusion of
ALT Theorem 2.4; no transport, minimum, or stopping premise is needed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyWitness

open Matrix Round ALTNormalizedCoarea ALTLowThreshold ALTGreedyMatrixChain
open ALTLowTransport ALTGreedyOverlap ALTProjectionTrace ALTGreedyPotential
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

def Improvement (U : k → unitary M) (R : M) (κ α : ℝ) : Prop :=
  ∀ P : M, IsProj P → P * R = P →
    normalizedEnergy U P ≤ κ * normalizedTrace P / 64 →
    ∃ F : M, IsProj F ∧
      normalizedDistSq P F ≤ (36 / κ) * normalizedEnergy U P ∧
      (1 / 3) * normalizedTrace P ≤ normalizedTrace F ∧
      normalizedTrace F ≤ (5 / 3) * normalizedTrace P ∧
      normalizedEnergy U F ≤ α * normalizedTrace P

def Bad (U : k → unitary M) (κ : ℝ) (B P : M) : Prop :=
  IsProj P ∧ P ≠ 0 ∧ P ≤ B ∧ normalizedEnergy U P < (κ / 64) * normalizedTrace P

structure LowBridge (U : k → unitary M) (R B W : M) (κ : ℝ) : Prop where
  initial : Wᴴ * W = B
  source : W * B = W
  good : R * W = W
  dist : ∀ Q : M, IsProj Q → Q ≤ B →
    normalizedDistSq Q (W * Q * Wᴴ) ≤ (κ / 256) * normalizedTrace Q
  energy : ∀ Q : M, IsProj Q → Q ≤ B →
    normalizedEnergy U (W * Q * Wᴴ) ≤
      2 * normalizedEnergy U Q + (κ / 128) * normalizedTrace Q

def Eligible (U : k → unitary M) (R : M) (κ : ℝ) (S F P : M) : Prop :=
  ∃ W : M, LowBridge U R (lowCut S (κ / 512)) W κ ∧
    MinimalFor (Bad U κ (W * Wᴴ)) Matrix.rank P ∧
    normalizedTrace F ≤ (5 / 3) * normalizedTrace P

theorem exists_low_bridge (U : k → unitary M) (R S : M) (hR : IsProj R)
    (hS : S.PosSemidef) (hRS : 1 - R ≤ S)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    ∃ W : M, LowBridge U R (lowCut S (κ / 512)) W κ := by
  obtain ⟨W, hI, hB, hR, hD⟩ := transported_low_cut U R S hR hS hRS (κ / 512)
    (by positivity) (by linarith)
  refine ⟨W, hI, hB, hR, fun Q hQ hQB => ?_, fun Q hQ hQB => ?_⟩
  · rw [show κ / 256 = 2 * (κ / 512) by ring]
    exact (hD Q hQ hQB).1
  · rw [show κ / 128 = 4 * (κ / 512) by ring]
    exact (hD Q hQ hQB).2

omit [DecidableEq d] [Nonempty d] in
theorem target_projection {B W : M} (hW : Wᴴ * W = B) (hWB : W * B = W) :
    IsProj (W * Wᴴ) := by
  refine ⟨by simp, ?_⟩
  calc
    _ = (W * (Wᴴ * W)) * Wᴴ := by noncomm_ring
    _ = _ := by rw [hW, hWB]

omit [DecidableEq d] [Nonempty d] in
theorem pull_back {B W P : M} (hB : IsProj B) (hWB : W * B = W)
    (hP : IsProj P) (hPW : P ≤ W * Wᴴ) (hW : Wᴴ * W = B) :
    let Q := Wᴴ * P * W
    IsProj Q ∧ Q ≤ B ∧ W * Q * Wᴴ = P := by
  let D := W * Wᴴ
  have hD : IsProj D := target_projection hW hWB
  have hDP := support_left D P hD hP hPW
  have hPD := support_right D P hD hP hPW
  let Q := Wᴴ * P * W
  have hQ : IsProj Q := by
    have hW' : (Wᴴ)ᴴ * Wᴴ = D := by rw [Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.conjTranspose_conjTranspose] using pull_push_projection Wᴴ D P hW' hP hDP
  have hQB : Q ≤ B := by
    apply ALTOrthogonalPieces.subprojection_le B Q hB hQ
    have he : B * Wᴴ = Wᴴ := by
      simpa only [Matrix.conjTranspose_mul, hB.1] using congrArg Matrix.conjTranspose hWB
    unfold Q
    rw [← Matrix.mul_assoc B (Wᴴ * P), ← Matrix.mul_assoc B Wᴴ, he]
  refine ⟨hQ, hQB, ?_⟩
  calc
    W * Q * Wᴴ = D * P * D := by unfold Q D; noncomm_ring
    _ = P := by rw [hDP, hPD]

omit [DecidableEq d] in
theorem trace_nonneg (P : M) (hP : IsProj P) : 0 ≤ normalizedTrace P :=
  ALTProjectionImprove.normalizedTrace_nonneg P hP.posSemidef

omit [Nonempty k] in
theorem selected_witness (U : k → unitary M) (R S W : M)
    (hR : IsProj R) (hS : S.PosSemidef) (κ α : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hImp : Improvement U R κ α)
    (hW : LowBridge U R (lowCut S (κ / 512)) W κ)
    (hBad : ∃ P : M, Bad U κ (W * Wᴴ) P) :
    ∃ F P : M, Witness U κ α S F P ∧ Eligible U R κ S F P := by
  obtain ⟨P, hMin⟩ := exists_minimalFor_of_wellFoundedLT _ Matrix.rank hBad
  obtain ⟨hP, hP0, hPW, hEn⟩ := hMin.prop
  let B := lowCut S (κ / 512)
  have hB : IsProj B := lowCut_isProj S hS.isHermitian _
  have hD := target_projection hW.initial hW.source
  have hDR : W * Wᴴ ≤ R := ALTOrthogonalPieces.subprojection_le R _ hR hD
    (by rw [← Matrix.mul_assoc, hW.good])
  obtain ⟨F, hF, hNear, hF₁, hF₂, hEF⟩ :=
    hImp P hP (support_right R P hR hP (hPW.trans hDR)) (by linarith only [hEn])
  let Q := Wᴴ * P * W
  obtain ⟨hQ, hQB, hRec⟩ := pull_back hB hW.source hP hPW hW.initial
  have hQt : normalizedTrace Q = normalizedTrace P :=
    (push_trace W B Q hW.initial (support_left B Q hB hQ hQB)).symm.trans
      (congrArg normalizedTrace hRec)
  have hDist := hW.dist Q hQ hQB
  rw [hRec, hQt] at hDist
  have ht := trace_nonneg P hP
  have hDist' : normalizedDistSq Q P ≤ (1 / 256) * normalizedTrace P := by
    refine hDist.trans (mul_le_mul_of_nonneg_right ?_ ht)
    linarith
  have hNear' : normalizedDistSq P F ≤ (9 / 16) * normalizedTrace P := by
    apply hNear.trans
    refine (mul_le_mul_of_nonneg_left hEn.le (by positivity : 0 ≤ 36 / κ)).trans_eq ?_
    field_simp
    ring
  refine ⟨F, P, ⟨hP, hP0, hF, by linarith only [hF₁], ?_, hEF⟩, W, hW, hMin, hF₂⟩
  exact trace_half_of_two_distances B P Q F hQ hF hQB hQt hNear' hDist'

theorem stopped_expansion (U : k → unitary M) (R S : M) (hR : IsProj R)
    (hS : S.PosSemidef) (hRS : 1 - R ≤ S) (κ α : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hImp : Improvement U R κ α)
    (hStop : ∀ F P : M, Witness U κ α S F P → ¬ Eligible U R κ S F P)
    (Q : M) (hQ : IsProj Q) (hQB : Q ≤ lowCut S (κ / 512)) :
    (κ / 256) * normalizedTrace Q ≤ normalizedEnergy U Q := by
  obtain ⟨W, hW⟩ := exists_low_bridge U R S hR hS hRS κ hκ hκ'
  let B := lowCut S (κ / 512)
  have hB : IsProj B := lowCut_isProj S hS.isHermitian _
  have hBQ := support_left B Q hB hQ hQB
  let P := W * Q * Wᴴ
  have hP : IsProj P := pull_push_projection W B Q hW.initial hQ hBQ
  have hPt : normalizedTrace P = normalizedTrace Q := push_trace W B Q hW.initial hBQ
  have hEB := hW.energy Q hQ hQB
  change normalizedEnergy U P ≤ _ at hEB
  by_contra! hE
  have hPE : normalizedEnergy U P < (κ / 64) * normalizedTrace P := by
    rw [hPt]
    linarith only [hE, hEB]
  have hP0 : P ≠ 0 := by
    intro he
    simp [he, normalizedEnergy, ALTMatrixCoarea.energy, normalizedTrace] at hPE
  have hPW : P ≤ W * Wᴴ := by
    apply ALTOrthogonalPieces.subprojection_le _ _ (target_projection hW.initial hW.source) hP
    calc
      _ = W * ((Wᴴ * W) * Q) * Wᴴ := by unfold P; noncomm_ring
      _ = _ := by rw [hW.initial, hBQ]
  obtain ⟨F, P', hF, hEl⟩ := selected_witness U R S W hR hS κ α hκ hκ' hImp hW
    ⟨P, hP, hP0, hPW, hPE⟩
  exact hStop F P' hF hEl

omit [Nonempty d] [Nonempty k] in
theorem earlier_cut_expansion (U : k → unitary M) (R S F P : M) (hS : S.PosSemidef)
    (κ : ℝ) (hStep : Eligible U R κ S F P) (Q : M)
    (hQ : IsProj Q) (hQB : Q ≤ lowCut S (κ / 512)) (hRank : Q.rank < P.rank) :
    (κ / 256) * normalizedTrace Q ≤ normalizedEnergy U Q := by
  obtain ⟨W, hW, hMin, _⟩ := hStep
  let B := lowCut S (κ / 512)
  have hB : IsProj B := lowCut_isProj S hS.isHermitian _
  have hBQ := support_left B Q hB hQ hQB
  let X := W * Q * Wᴴ
  have hX : IsProj X := pull_push_projection W B Q hW.initial hQ hBQ
  have hXt : normalizedTrace X = normalizedTrace Q := push_trace W B Q hW.initial hBQ
  have hXr : X.rank = Q.rank := push_rank W B Q hW.initial hQ hBQ
  have hEB := hW.energy Q hQ hQB
  change normalizedEnergy U X ≤ _ at hEB
  by_contra! hE
  have hXE : normalizedEnergy U X < (κ / 64) * normalizedTrace X := by
    rw [hXt]
    linarith only [hE, hEB]
  have hX0 : X ≠ 0 := by
    intro he
    simp [he, normalizedEnergy, ALTMatrixCoarea.energy, normalizedTrace] at hXE
  have hXW : X ≤ W * Wᴴ := by
    apply ALTOrthogonalPieces.subprojection_le _ _ (target_projection hW.initial hW.source) hX
    calc
      _ = W * ((Wᴴ * W) * Q) * Wᴴ := by unfold X; noncomm_ring
      _ = _ := by rw [hW.initial, hBQ]
  apply hMin.not_prop_of_lt (j := X)
  · change X.rank < P.rank
    rwa [hXr]
  · exact ⟨hX, hX0, hXW, hXE⟩

omit [Nonempty k] in
theorem improved_rank_lt (U : k → unitary M) (R S F P : M)
    (κ α : ℝ) (hW : Witness U κ α S F P) (hStep : Eligible U R κ S F P) :
    F.rank < 2 * P.rank := by
  obtain ⟨_, _, _, hle⟩ := hStep
  have hd : 0 < (Fintype.card d : ℝ) := by positivity
  have hτ : 0 < normalizedTrace P := div_pos
    (lt_of_lt_of_le zero_lt_one
      (ALTMaximalBadFamily.trace_ge_one ⟨hW.candidate.1, hW.candidate.2⟩ hW.nonzero)) hd
  have hl : normalizedTrace F < 2 * normalizedTrace P := by linarith only [hle, hτ]
  unfold normalizedTrace at hl
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hd] at hl
  change ALTTraceCoverage.traceR F < 2 * ALTTraceCoverage.traceR P at hl
  rw [← ALTSpectralRankTrace.rank_proj_trace F hW.improved.1 hW.improved.2,
    ← ALTSpectralRankTrace.rank_proj_trace P hW.candidate.1 hW.candidate.2] at hl
  exact_mod_cast hl


theorem rank_minimal_chain (U : k → unitary M) (R : M) (hR : IsProj R)
    (κ α : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hα : 0 ≤ α)
    (hImp : Improvement U R κ α) :
    ∃ m ≤ 8 * Fintype.card d, ∃ T : ℕ → PositiveState d, (T 0).val = 1 - R ∧
      ∃ F P : Fin m → M,
        (∀ i, (T (i.val + 1)).val = (T i.val).val + F i ∧
          Witness U κ α (T i.val).val (F i) (P i) ∧
          Eligible U R κ (T i.val).val (F i) (P i)) ∧
        (∑ i, normalizedTrace (P i)) ≤ 8 ∧
        (∑ i, normalizedTrace (F i)) ≤ 8 / 3 ∧
        (∑ i, normalizedEnergy U (F i)) ≤ 8 * α ∧
        (∀ Q : M, IsProj Q → Q ≤ lowCut (T m).val (κ / 512) →
          (κ / 256) * normalizedTrace Q ≤ normalizedEnergy U Q) := by
  let S : PositiveState d := ⟨1 - R, hR.one_sub.posSemidef⟩
  obtain ⟨m, hm, T, hT, F, P, hSteps, hPt, hFt, hE, hStop⟩ :=
    terminal_matrix_chain U κ α hκ.le hκ' hα (Eligible U R κ) S
  have hT0 : (T 0).val = 1 - R := congrArg Subtype.val hT
  have hT' (i : ℕ) (hi : i ≤ m) : 1 - R ≤ (T i).val := by
    induction i with
    | zero => exact hT0.ge
    | succ i ih =>
      have hx : i < m := hi
      rw [(hSteps ⟨i, hx⟩).1]
      exact (ih hx.le).trans
        (le_add_of_nonneg_right (hSteps ⟨i, hx⟩).2.1.improved.posSemidef.nonneg)
  exact ⟨m, hm, T, hT0, F, P, hSteps, hPt, hFt, hE,
    stopped_expansion U R _ hR (T m).property (hT' m le_rfl) κ α hκ hκ' hImp hStop⟩

end Papers.LowTotalDegree.BCSHalting.ALTGreedyWitness
