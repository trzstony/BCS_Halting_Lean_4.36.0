module

public import Papers.LowTotalDegree.BCSHalting.TracialConditionalDisagreement
public import Papers.LowTotalDegree.BCSHalting.TracialSignParityCover
import Mathlib.Tactic

/-! The final conditional parity argument for three actual tracial sign
predictions. If their product is one, the three disagreement bounds
on the joint good area force the corrected parity to be right there. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCorrectedParity

open Filter CenterSignRounding TracialHilbertAction TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterCodeSeparation TracialCenterPositiveAlgebra
open TracialMajorityWeakMass TracialEventUnion TracialSignParityCover

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "Neg" => fun a : Signs dim Ω Z => negative dim Ω (signElement dim Ω Z a)

def goodFailure (r₁ r₂ r₃ : Signs dim Ω Z) (X Y W : E dim Ω) : E dim Ω :=
  ((Neg (r₁ * r₂ * r₃) * X) * Y) * W

theorem good_failure_pos (r₁ r₂ r₃ : Signs dim Ω Z) {X Y W : E dim Ω}
    (hX : PositiveBox dim Ω Z X) (hY : PositiveBox dim Ω Z Y) (hW : PositiveBox dim Ω Z W) :
    PositiveBox dim Ω Z (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) :=
  pos_mul dim Ω Z (pos_mul dim Ω Z (pos_mul dim Ω Z (negative_sign_box dim Ω Z _) hX) hY) hW

set_option maxHeartbeats 1600000 in
-- Combine the three pairwise commuting masks in the noncommutative ambient ring.
theorem corrected_parity_le (a₁ a₂ a₃ r₁ r₂ r₃ : Signs dim Ω Z)
    (hRaw : a₁ * a₂ * a₃ = 1)
    {X Y W : E dim Ω}
    (hX : IsEvent dim Ω X) (hY : IsEvent dim Ω Y) (hW : IsEvent dim Ω W)
    (hXp : PositiveBox dim Ω Z X) (hYp : PositiveBox dim Ω Z Y) (hWp : PositiveBox dim Ω Z W)
    (h₁ : joint dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) (Neg (a₁ * r₁)) ≤
      (1 / 10 : ℝ) * mass dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W))
    (h₂ : joint dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) (Neg (a₂ * r₂)) ≤
      (1 / 10 : ℝ) * mass dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W))
    (h₃ : joint dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) (Neg (a₃ * r₃)) ≤
      (1 / 10 : ℝ) * mass dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W)) :
    mass dim Ω (Neg (r₁ * r₂ * r₃)) ≤
      mass dim Ω (1 - X) + mass dim Ω (1 - Y) + mass dim Ω (1 - W) := by
  let B := Neg (r₁ * r₂ * r₃)
  let T := goodFailure dim Ω Z r₁ r₂ r₃ X Y W
  have hB := negative_sign_event dim Ω Z (r₁ * r₂ * r₃)
  have hBp := negative_sign_box dim Ω Z (r₁ * r₂ * r₃)
  have hBX := event_mul dim Ω hB hX (pos_commute dim Ω Z hBp hXp)
  have hBXp := pos_mul dim Ω Z hBp hXp
  have hBXY := event_mul dim Ω hBX hY (pos_commute dim Ω Z hBXp hYp)
  have hBXYp := pos_mul dim Ω Z hBXp hYp
  have hTe : IsEvent dim Ω T := event_mul dim Ω hBXY hW (pos_commute dim Ω Z hBXYp hWp)
  have hTp := good_failure_pos dim Ω Z r₁ r₂ r₃ hXp hYp hWp
  let d₁ := a₁ * r₁
  let d₂ := a₂ * r₂
  let d₃ := a₃ * r₃
  have hD : d₁ * d₂ * d₃ = r₁ * r₂ * r₃ := by
    change (a₁ * r₁) * (a₂ * r₂) * (a₃ * r₃) = _
    calc
      _ = (a₁ * a₂ * a₃) * (r₁ * r₂ * r₃) := by ac_rfl
      _ = _ := by rw [hRaw, one_mul]
  have hTB : T * B = T := by
    let V := X * Y * W
    have hv := pos_mul dim Ω Z (pos_mul dim Ω Z hXp hYp) hWp
    have hV : T = B * V := by unfold T goodFailure V B; noncomm_ring
    rw [hV, mul_assoc B V B, (pos_commute dim Ω Z hv hBp).eq, ← mul_assoc, hB.2]
  have hCover : ((T * (1 - Neg d₁)) * (1 - Neg d₂)) * (1 - Neg d₃) = 0 := by
    apply masked_parity_cover dim Ω Z d₁ d₂ d₃ T
    rw [hD]
    exact hTB
  have hDPos (a : Signs dim Ω Z) := negative_sign_box dim Ω Z a
  have hUnion := masked_union3 dim Ω hTe (negative_sign_event dim Ω Z d₁)
    (negative_sign_event dim Ω Z d₂) (negative_sign_event dim Ω Z d₃)
    (pos_commute dim Ω Z hTp (hDPos d₁)) (pos_commute dim Ω Z hTp (hDPos d₂))
    (pos_commute dim Ω Z hTp (hDPos d₃)) (pos_commute dim Ω Z (hDPos d₁) (hDPos d₂))
    (pos_commute dim Ω Z (hDPos d₁) (hDPos d₃)) (pos_commute dim Ω Z (hDPos d₂) (hDPos d₃))
    hCover
  have hZero : T = 0 := by
    by_contra hne
    have hTpos := mass_pos dim Ω hTe hne
    change mass dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) > 0 at hTpos
    change mass dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) ≤
      joint dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) (Neg (a₁ * r₁)) +
      joint dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) (Neg (a₂ * r₂)) +
      joint dim Ω (goodFailure dim Ω Z r₁ r₂ r₃ X Y W) (Neg (a₃ * r₃)) at hUnion
    linarith only [hTpos, hUnion, h₁, h₂, h₃]
  have hBXc := pos_compl dim Ω Z hXp
  have hBYc := pos_compl dim Ω Z hYp
  have hBWc := pos_compl dim Ω Z hWp
  have hCover' : ((B * (1 - (1 - X))) * (1 - (1 - Y))) * (1 - (1 - W)) = 0 := by
    rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel]
    exact hZero
  have hBound := masked_union3 dim Ω hB (event_complement dim Ω hX) (event_complement dim Ω hY)
    (event_complement dim Ω hW) (pos_commute dim Ω Z hBp hBXc) (pos_commute dim Ω Z hBp hBYc)
    (pos_commute dim Ω Z hBp hBWc) (pos_commute dim Ω Z hBXc hBYc)
    (pos_commute dim Ω Z hBXc hBWc) (pos_commute dim Ω Z hBYc hBWc) hCover'
  have hMass (A : E dim Ω) (hAe : IsEvent dim Ω A) (hAp : PositiveBox dim Ω Z A) :
      joint dim Ω B A ≤ mass dim Ω A := by
    apply event_mass_mono dim Ω (event_mul dim Ω hB hAe (pos_commute dim Ω Z hBp hAp)) hAe
      (pos_commute dim Ω Z (pos_mul dim Ω Z hBp hAp) hAp)
    rw [mul_assoc, hAe.2]
  exact hBound.trans (add_le_add
    (add_le_add (hMass _ (event_complement dim Ω hX) hBXc)
      (hMass _ (event_complement dim Ω hY) hBYc))
    (hMass _ (event_complement dim Ω hW) hBWc))

end Papers.LowTotalDegree.BCSHalting.TracialCorrectedParity
