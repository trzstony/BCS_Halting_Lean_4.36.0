module

public import Papers.LowTotalDegree.BCSHalting.ALTMinimumBridgeFrame
public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyRankLoss
import Mathlib.Tactic

/-! Simultaneous physical frames from a single minimum-rank source per
class, with exact orthogonality, product residual and trace loss. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMinimumClassAssembly

open Matrix Round ALTClassFrames ALTRectangularPartialBridge ALTMinimumBridgeFrame
open ALTActualPowerProductEnergy ALTActualHighBridge ALTContractionLift
open ALTMatrixSmoothing ALTAssemblyRankLoss ALTDiagonalPowerDecay ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d C K : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
local notation "M" => Matrix d d ℂ
variable (n : C → ℕ) (P : K → Matrix d d ℂ) (source : C → K)
variable (place : Slot n → K)
local notation "r" => (fun c => Matrix.rank (P (source c)))

def frames (B : ∀ c j, Bridge (P (place ⟨c, j⟩)) (P (source c)))
    (J : ∀ c, Matrix d (Fin ((P (source c)).rank)) ℂ) :
    ∀ c, Fin (n c) → Matrix d (Fin ((P (source c)).rank)) ℂ :=
  fun c j => transportFrame (B c j) (J c)

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem frames_left (B : ∀ c j, Bridge (P (place ⟨c, j⟩)) (P (source c)))
    (J : ∀ c, Matrix d (Fin ((P (source c)).rank)) ℂ) (c : C) (j : Fin (n c)) :
    P (place ⟨c, j⟩) * frames n P source place B J c j = frames n P source place B J c j :=
  left_transportFrame _ _

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem frames_gram (B : ∀ c j, Bridge (P (place ⟨c, j⟩)) (P (source c)))
    (J : ∀ c, Matrix d (Fin ((P (source c)).rank)) ℂ)
    (hP : ∀ i, IsProj (P i)) (hSame : Function.Injective place)
    (hOrth : ∀ i j, i ≠ j → P i * P j = 0)
    (hRank : ∀ c j, (P (source c)).rank ≤ (P (place ⟨c, j⟩)).rank)
    (hJ : ∀ c, (J c)ᴴ * J c = 1) (hJJ : ∀ c, J c * (J c)ᴴ = P (source c)) :
    Gram n r (frames n P source place B J) := by
  refine ⟨fun c j => gram_transportFrame (B c j) (hP _) (hRank c j) _ (hJ c) (hJJ c), ?_⟩
  intro i j hij
  let V := frames n P source place B J
  have hi := frames_left n P source place B J i.1 i.2
  have hj := frames_left n P source place B J j.1 j.2
  have hAdj : (V i.1 i.2)ᴴ * P (place i) = (V i.1 i.2)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, (hP (place i)).1] using congrArg Matrix.conjTranspose hi
  change (V i.1 i.2)ᴴ * V j.1 j.2 = 0
  calc
    _ = ((V i.1 i.2)ᴴ * P (place i)) * (P (place j) * V j.1 j.2) := by rw [hAdj, hj]
    _ = 0 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P (place i)),
      hOrth _ _ (fun h => hij (hSame h)), Matrix.zero_mul, Matrix.mul_zero]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem frame_unit_product (B : ∀ c j, Bridge (P (place ⟨c, j⟩)) (P (source c)))
    (J : ∀ c, Matrix d (Fin ((P (source c)).rank)) ℂ)
    (hJJ : ∀ c, J c * (J c)ᴴ = P (source c)) (c : C) (i j : Fin (n c)) :
    units n r (frames n P source place B J) c i j = (B c i).val * (B c j).valᴴ :=
  units_transportFrame _ _ _ (hJJ c)

set_option maxHeartbeats 650000 in
-- Elaborate the dependent frame coordinates and the physical product together.
omit [Fintype C] [DecidableEq C] in
theorem frame_unit_residual {k : Type} [Fintype k] [Nonempty k] (U : k → unitary M) (N : ℕ)
    (B : ∀ c j, Bridge (P (place ⟨c, j⟩)) (P (source c)))
    (J : ∀ c, Matrix d (Fin ((P (source c)).rank)) ℂ)
    (hJJ : ∀ c, J c * (J c)ᴴ = P (source c)) (ρ : ℝ)
    (hE : ∀ c j, √(dissipation (transition U ^ N) (B c j).val) ≤
      14 * √ρ * √((P (source c)).rank : ℝ))
    (c : C) (i j : Fin (n c)) :
    let W := units n r (frames n P source place B J) c i j
    ‖(transition U ^ N) W - W‖ ≤ 56 * √ρ * √((P (source c)).rank : ℝ) := by
  dsimp only
  rw [frame_unit_product n P source place B J hJJ]
  let A₀ : M := (B c i).val
  let B₀ : M := (B c j).val
  have hA₀ : Contraction A₀ := (B c i).contraction
  have hB₀ : Contraction B₀ := (B c j).contraction
  have hAdj : Contraction B₀ᴴ := by
    change (1 - (B₀ᴴ)ᴴ * B₀ᴴ).PosSemidef
    rw [Matrix.conjTranspose_conjTranspose]
    exact opposite_contraction B₀ hB₀
  have h := actual_power_product_residual U N A₀ B₀ᴴ hA₀ hAdj
  rw [power_dissipation_adj] at h
  apply h.trans
  have h2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hE' : √(dissipation (transition U ^ N) A₀) +
      √(dissipation (transition U ^ N) B₀) ≤ _ :=
    add_le_add (hE c i) (hE c j)
  have h3 := mul_le_mul h2 hE' (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)
  exact h3.trans_eq (by ring)

omit [DecidableEq d] [DecidableEq C] in
theorem frames_rank_loss (B : ∀ c j, Bridge (P (place ⟨c, j⟩)) (P (source c)))
    (J : ∀ c, Matrix d (Fin ((P (source c)).rank)) ℂ)
    (hg : Gram n r (frames n P source place B J)) (hP : ∀ i, IsProj (P i)) (ρ : ℝ)
    (hRank : ∀ c j, (1 - 3 * ρ) * ((P (place ⟨c, j⟩)).rank : ℝ) ≤ (P (source c)).rank) :
    ((∑ c, ∑ j : Fin (n c), P (place ⟨c, j⟩)) -
      support n r (frames n P source place B J)).trace.re ≤
      3 * ρ * (∑ c, ∑ j : Fin (n c), P (place ⟨c, j⟩)).trace.re := by
  apply rank_loss n r _ hg (fun c j => P (place ⟨c, j⟩)) (3 * ρ)
  intro c j
  rw [trace_rank_of_proj _ (hP _), Complex.natCast_re]
  linarith only [hRank c j]

end Papers.LowTotalDegree.BCSHalting.ALTMinimumClassAssembly
