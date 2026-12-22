module

public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingBounds
public import Papers.LowTotalDegree.BCSHalting.ALTTracialTransition
public import Papers.LowTotalDegree.BCSHalting.SmoothingDiagonal
import Mathlib.Tactic

/-! Transfer a fixed-power bound in the actual tracial completion to
all coordinate contractions and select one common increasing depth. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowers

open Filter Set Matrix
open TracialMatrixQuotient TracialDenseBounds
open ALTTracialTransition ALTMatrixSmoothing ALTSignedMatrixFamily
open ALTSmoothingBounds ALTContractionLift EffectiveMatrixSOS
open scoped Matrix.Norms.Frobenius ComplexOrder Topology

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

abbrev Test (i : ℕ) := {X : M dim i // Contraction X}

def zeroTest (i : ℕ) : Test dim i := ⟨0, by simpa [Contraction] using PosSemidef.one⟩

def powerDiff (U : k → Units dim) (i j l : ℕ) (X : Test dim i) : ℝ :=
  norm₂ dim i (((transition (fun g => U g i) ^ j) X.1) -
    ((transition (fun g => U g i) ^ l) X.1))

def powerSup (U : k → Units dim) (i j l : ℕ) : ℝ :=
  sSup (range (powerDiff dim U i j l))

theorem test_norm_le (i : ℕ) (X : Test dim i) : norm₂ dim i X.1 ≤ 1 := by
  have h := normalizedVec_mem_unitBall X.1 X.2
  rw [norm_normalizedVec, Fintype.card_fin] at h
  exact h

theorem powerDiff_le_two (U : k → Units dim) (i j l : ℕ) (X : Test dim i) :
    powerDiff dim U i j l X ≤ 2 := by
  unfold powerDiff norm₂
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  have step (d : ℕ) :
      ‖(transition (fun g => U g i) ^ d) X.1‖ / Real.sqrt (dim i) ≤ 1 :=
    (div_le_div_of_nonneg_right (power_norm_le _ d X.1) (Real.sqrt_nonneg _)).trans
      (test_norm_le dim i X)
  linarith only [step j, step l]

theorem power_le_powerSup (U : k → Units dim) (i j l : ℕ) (X : Test dim i) :
    powerDiff dim U i j l X ≤ powerSup dim U i j l :=
  le_csSup ⟨2, fun _ ⟨Y, hY⟩ => hY ▸ powerDiff_le_two dim U i j l Y⟩ (mem_range_self X)

theorem lifted_test_norm_le (X : (i : ℕ) → Test dim i) :
    ‖dense dim Ω (boundedLift dim X)‖ ≤ 1 :=
  le_of_tendsto (dense_norm_limit dim Ω (boundedLift dim X))
    (Eventually.of_forall fun i => test_norm_le dim i (X i))

omit [Nonempty k] in
theorem fixed_comparison_eventually (U : k → Units dim) (j l : ℕ) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hP : ‖completedTransition dim Ω U ^ j - completedTransition dim Ω U ^ l‖ ≤ C) :
    ∀ᶠ i in (↑Ω : Filter ℕ), powerSup dim U i j l ≤ C + ε := by
  classical
  have hPick (i : ℕ) : ∃ X : Test dim i,
      (∃ Y : Test dim i, C + ε < powerDiff dim U i j l Y) →
        C + ε < powerDiff dim U i j l X := by
    by_cases h : ∃ Y : Test dim i, C + ε < powerDiff dim U i j l Y
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨zeroTest dim i, h.elim⟩
  choose X hX using hPick
  let Y := boundedLift dim X
  let T := completedTransition dim Ω U
  have hLim : Tendsto (fun i => powerDiff dim U i j l (X i)) Ω
      (𝓝 ‖(T^j - T^l) (dense dim Ω Y)‖) := by
    change Tendsto (fun i => norm₂ dim i (((transition (fun g => U g i) ^ j) (Y.val i)) -
      ((transition (fun g => U g i) ^ l) (Y.val i)))) Ω
        (𝓝 ‖(T^j - T^l) (dense dim Ω Y)‖)
    simpa only [sub_apply] using fixed_power_norm_limit dim Ω U j l Y
  have hLimC : ‖(T^j - T^l) (dense dim Ω Y)‖ ≤ C := by
    have hl := (T^j - T^l).le_opNorm (dense dim Ω Y)
    calc
      _ ≤ ‖T^j - T^l‖ * ‖dense dim Ω Y‖ := hl
      _ ≤ C * 1 := mul_le_mul hP (lifted_test_norm_le dim Ω X) (norm_nonneg _) hC
      _ = C := mul_one C
  filter_upwards [hLim.eventually_lt_const (hLimC.trans_lt (lt_add_of_pos_right C hε))] with i hi
  apply csSup_le ⟨powerDiff dim U i j l (zeroTest dim i), mem_range_self _⟩
  rintro _ ⟨W, rfl⟩
  exact le_of_not_gt fun h => (not_lt_of_ge hi.le) (hX i ⟨W, h⟩)

theorem exists_powers_depth (U : k → Units dim) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (r : ℝ) (hr : 0 ≤ r)
    (hP : ∀ j l, 1 ≤ j → j ≤ l →
      ‖completedTransition dim Ω U ^ j - completedTransition dim Ω U ^ l‖ ≤ r ^ j) :
    ∃ d : ℕ → ℕ, Tendsto d Ω atTop ∧
      ∀ i j, 1 ≤ j → j ≤ d i → ∀ X : Test dim i,
        powerDiff dim U i j (d i) X ≤ r ^ j + 1 / ((d i : ℝ) + 1) := by
  obtain ⟨d, hD, _, hGood⟩ := SmoothingDiagonal.exists_depth (↑Ω : Filter ℕ)
    (tendsto_id.mono_left hΩ) (powerSup dim U) r
    (fun j l hj hjl ε hε => fixed_comparison_eventually dim Ω U j l _ ε
      (pow_nonneg hr _) hε (hP j l hj hjl))
  exact ⟨d, hD, fun i j hj hjd X =>
    (power_le_powerSup dim U i j (d i) X).trans (hGood i j (d i) hj hjd le_rfl)⟩

def variablePower (U : k → Units dim) (d : ℕ → ℕ) (X : BSeq dim) : BSeq dim := by
  refine ⟨fun i => (transition (fun g => U g i) ^ d i) (X.val i), ?_⟩
  obtain ⟨K, hk, hX⟩ := X.property
  exact ⟨K, hk, fun i => power_multiplier_bound _ _ _ _ (hX i)⟩

end Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowers
