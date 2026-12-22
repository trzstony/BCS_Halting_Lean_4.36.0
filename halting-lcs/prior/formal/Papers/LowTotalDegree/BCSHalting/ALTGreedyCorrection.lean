module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyWitness
public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingControl
import Mathlib.Tactic

/-! Apply ALT's checked orthogonalization to its actual rank-minimal
greedy trajectory. All prefix quantities refer to the same trajectory. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyCorrection

open Matrix Round ALTNormalizedCoarea ALTLowThreshold ALTGreedyMatrixChain ALTGreedyWitness
open ALTStoppedCoverage ALTResolventBoundarySymmetry
open ALTSmoothingControl ALTEnergyVectors ALTProjectionThreshold
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

omit [Nonempty d] in
theorem energy_proj_le_trace (U : k → unitary M) (P : M) (hP : IsProj P) :
    normalizedEnergy U P ≤ normalizedTrace P := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (energyVec_le_norm U P) 2
  rw [energyVec_norm_sq, EffectiveMatrixSOS.norm_normalizedVec, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card d : ℝ)), frobenius_sq_trace, hP.1, hP.2] at h
  exact h

def family (R : M) {m : ℕ} (F : Fin m → M) : ℕ → M
  | 0 => 1 - R
  | i + 1 => if hi : i < m then F ⟨i, hi⟩ else 0

omit [Fintype d] [Nonempty d] in
theorem family_index (R : M) {m : ℕ} (F : Fin m → M) (i : Fin m) :
    family R F (i.val + 1) = F i := dite_eq_left i.isLt

omit [Nonempty d] in
theorem family_projection (R : M) {m : ℕ} (F : Fin m → M) (hR : IsProj R)
    (hF : ∀ i, IsProj (F i)) (n : ℕ) : IsProj (family R F n) := by
  cases n with
  | zero => exact hR.one_sub
  | succ i =>
    by_cases hi : i < m
    · simpa only [family, dite_eq_left hi] using hF ⟨i, hi⟩
    · simp [family, dite_eq_right hi, IsProj]

omit [Nonempty d] in
theorem prefix_family (R : M) {m : ℕ} (F : Fin m → M) (T : ℕ → PositiveState d)
    (hT : (T 0).val = 1 - R)
    (hStep : ∀ i : Fin m, (T (i.val + 1)).val = (T i.val).val + F i)
    (n : ℕ) (hn : n ≤ m) :
    prefixSum (family R F) (n + 1) = (T n).val := by
  induction n with
  | zero => simpa [prefixSum, family] using hT.symm
  | succ n ih =>
    have hi : n < m := hn
    rw [show prefixSum (family R F) (n + 1 + 1) =
      prefixSum (family R F) (n + 1) + family R F (n + 1) from
        Finset.sum_range_succ _ _, ih hi.le, hStep ⟨n, hi⟩]
    rw [family_index R F ⟨n, hi⟩]

omit [Fintype d] [Nonempty d] in
theorem sum_family (R : M) {m : ℕ} (F : Fin m → M) (g : M → ℝ) :
    (∑ i : Fin (m + 1), g (family R F i.val)) = g (1 - R) + ∑ i, g (F i) := by
  rw [Fin.sum_univ_succ]
  exact congrArg (g (1 - R) + ·)
    (Finset.sum_congr rfl fun i _ => congrArg g (family_index R F i))

structure CorrectedFamily (U : k → unitary M) (R : M) (κ α η : ℝ) (m : ℕ) where
  states : ℕ → PositiveState d
  start : (states 0).val = 1 - R
  corrected : Fin m → M
  candidates : Fin m → M
  steps : ∀ i, (states (i.val + 1)).val = (states i.val).val + corrected i ∧
    Witness U κ α (states i.val).val (corrected i) (candidates i) ∧
    Eligible U R κ (states i.val).val (corrected i) (candidates i)
  partialIsometries : Fin m → M
  projections : ∀ i, IsProj ((partialIsometries i)ᴴ * partialIsometries i) ∧
    IsProj (partialIsometries i * (partialIsometries i)ᴴ)
  orthogonal : ∀ i j, i ≠ j →
    ((partialIsometries i)ᴴ * partialIsometries i) *
      ((partialIsometries j)ᴴ * partialIsometries j) = 0
  ranks : ∀ i, ((partialIsometries i)ᴴ * partialIsometries i).rank ≤ (corrected i).rank
  energy : (∑ i, normalizedEnergy U (partialIsometries i)) ≤ 1200 * η ^ 2
  precoverage : (∑ i, normalizedTrace ((states i.val).val * (states i.val).val *
      (partialIsometries i * (partialIsometries i)ᴴ))) ≤ 3 * η
  deficit : normalizedTrace (1 - ∑ i, (partialIsometries i)ᴴ * partialIsometries i) ≤ 12 * η

theorem rank_minimal_corrected_cover (U : k → unitary M) (R : M) (hR : IsProj R)
    (κ α η : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1 / 3)
    (hImp : Improvement U R κ α) (hRsmall : normalizedTrace (1 - R) ≤ α)
    (hη : 0 < η) (hη' : η ≤ 1 / 8) (hηκ : η ≤ κ / 1024)
    (hαexp : 9 * α ≤ Real.exp (-η⁻¹ ^ 4))
    (hRate : α + 128 * √(2 * (9 * α)) / (κ * cutoffWidth κ) ≤ η) :
    ∃ m ≤ 8 * Fintype.card d, Nonempty (CorrectedFamily U R κ α η m) := by
  obtain ⟨m, hm, T, hStart, F, P, hStep, _, hTrace, hEnergy, hStop⟩ :=
    rank_minimal_chain U R hR κ α hκ hκ' hα hImp
  let f := family R F
  have hF (i : Fin m) := (hStep i).2.1.improved
  have hpref (n : ℕ) (hn : n ≤ m) : prefixSum f (n + 1) = (T n).val :=
    prefix_family R F T hStart (fun i => (hStep i).1) n hn
  have hTr : (∑ i : Fin (m + 1), normalizedTrace (f i.val)) ≤ 3 := by
    change (∑ i : Fin (m + 1), normalizedTrace (family R F i.val)) ≤ 3
    rw [sum_family]
    linarith only [hRsmall, hα', hTrace]
  have hEn : (∑ i : Fin (m + 1), normalizedEnergy U (f i.val)) ≤ 9 * α := by
    change (∑ i : Fin (m + 1), normalizedEnergy U (family R F i.val)) ≤ 9 * α
    rw [sum_family]
    have hhead := (energy_proj_le_trace U (1 - R) hR.one_sub).trans hRsmall
    linarith only [hhead, hEnergy]
  obtain ⟨V, hV₁, hV₂, hV₃, hV₄, hV₅, hV₆⟩ :=
    stopped_covering_family U f (family_projection R F hR hF) m κ η (9 * α)
      hκ hη hη' hηκ hTr hEn hαexp (by rw [hpref m le_rfl]; exact hStop)
      (by
        change normalizedTrace (1 - R) + _ ≤ η
        linarith only [hRsmall, hRate])
  refine ⟨m, hm, ⟨⟨T, hStart, F, P, hStep, V, hV₁, hV₂, ?_, hV₄, ?_, hV₆⟩⟩⟩
  · intro i
    rw [← family_index R F i]
    exact hV₃ i
  · refine le_trans (le_of_eq ?_) hV₅
    exact Finset.sum_congr rfl fun i _ => by rw [hpref i.val i.isLt.le]

end Papers.LowTotalDegree.BCSHalting.ALTGreedyCorrection
