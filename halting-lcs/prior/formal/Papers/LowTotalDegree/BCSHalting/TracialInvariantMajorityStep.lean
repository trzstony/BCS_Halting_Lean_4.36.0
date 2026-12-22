module

public import Papers.LowTotalDegree.BCSHalting.TracialCorrectedParity
import Mathlib.Tactic

/-! Assemble the exact 3600θ²ε corrected parity estimate on the actual
tracial sign algebra. Each of the three input rows supplies its two
previous spectral mass estimates and the indicated fixedness laws. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialInvariantMajorityStep

open Filter CenterSignRounding TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialCenterInvariantL2 TracialSignIndicators
open TracialCenterCanonicalSign TracialCenterSpectralCovariance TracialConditionalGood
open TracialCenterPositiveAlgebra TracialCenterWeakMask TracialWeakMaskCovariance
open TracialCenterMarginEvent TracialCenterPlaneMargin TracialConditionalDisagreement
open TracialMajorityWeakMass TracialCorrectedParity
open TracialCenterHamming TracialCenterCodeSeparation
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim) (P : Subgroup G)

local notation "el" => signElement dim Ω Z
local notation "act" => exactAction dim (Ω : Filter ℕ) φ

structure Piece (ε : ℝ) where
  pred : Signs dim Ω Z
  line : ∀ i, J i → ℝ
  plane : ∀ i, J i → ℝ
  planeBound : ∀ i j, |plane i j| ≤ 1
  planeExpectation : TracialConditionalExpectation.expectation dim Ω hΩ (φ.comp P.subtype)
    (el pred) = q dim Ω (ofCoefficients dim Z plane planeBound)
  signFixed : ∀ s ∈ P, act s (el (canonicalSign dim Ω Z hΩ line)) =
    el (canonicalSign dim Ω Z hΩ line)
  goodFixed : ∀ s ∈ P, act s (goodEvent dim Ω Z hΩ line plane) = goodEvent dim Ω Z hΩ line plane
  weakMass : mass dim Ω (weakEvent dim Ω Z hΩ line) ≤ 800 * (1 / 10000 : ℝ) ^ 2 * ε
  marginMass : mass dim Ω (marginEvent dim Ω Z hΩ (halfDifference line plane) (1 / 20)) ≤
    400 * (1 / 10000 : ℝ) ^ 2 * ε

variable {ε : ℝ}
local notation "PieceType" => Piece dim Ω Z hΩ φ P ε

def corrected (d : PieceType) : Signs dim Ω Z := canonicalSign dim Ω Z hΩ d.line

def good (d : PieceType) : E dim Ω := goodEvent dim Ω Z hΩ d.line d.plane

theorem good_isEvent (d : PieceType) : IsEvent dim Ω (good dim Ω Z hΩ φ P d) := by
  have hW := weak_isEvent dim Ω Z hΩ d.line
  have hM := margin_isEvent dim Ω Z hΩ (halfDifference d.line d.plane) (1 / 20)
  exact event_mul dim Ω (event_complement dim Ω hW) (event_complement dim Ω hM)
    (pos_commute dim Ω Z (pos_compl dim Ω Z (positive_sign_box dim Ω Z _))
      (pos_compl dim Ω Z (positive_sign_box dim Ω Z _)))

theorem good_pos (d : PieceType) : PositiveBox dim Ω Z (good dim Ω Z hΩ φ P d) :=
  pos_goodEvent dim Ω Z hΩ d.line d.plane

theorem good_compl_mass (d : PieceType) :
    mass dim Ω (1 - good dim Ω Z hΩ φ P d) ≤ 1200 * (1 / 10000 : ℝ) ^ 2 * ε := by
  let B := weakEvent dim Ω Z hΩ d.line
  let E := marginEvent dim Ω Z hΩ (halfDifference d.line d.plane) (1 / 20)
  have hBE : IsEvent dim Ω (B * E) := event_mul dim Ω (weak_isEvent dim Ω Z hΩ d.line)
    (margin_isEvent dim Ω Z hΩ (halfDifference d.line d.plane) (1 / 20))
    (pos_commute dim Ω Z (positive_sign_box dim Ω Z _) (positive_sign_box dim Ω Z _))
  have hEq : 1 - good dim Ω Z hΩ φ P d = B + E - B * E := by
    change 1 - (1 - B) * (1 - E) = B + E - B * E
    noncomm_ring
  rw [hEq, mass_sub, mass_add]
  exact (sub_le_self _ (mass_nonneg dim Ω hBE)).trans (by
    have hB := d.weakMass
    have hE := d.marginMass
    change mass dim Ω B ≤ _ at hB
    change mass dim Ω E ≤ _ at hE
    linarith only [hB, hE])

set_option maxHeartbeats 1600000 in
-- Assemble the actual masks, automorphisms and three conditional estimates.
theorem contraction_from_piece_data (d₁ d₂ d₃ : PieceType)
    (hRaw : d₁.pred * d₂.pred * d₃.pred = 1) :
    hamming dim Ω Z (corrected dim Ω Z hΩ φ P d₁ * corrected dim Ω Z hΩ φ P d₂)
        (corrected dim Ω Z hΩ φ P d₃) ≤ 3600 * (1 / 10000 : ℝ) ^ 2 * ε := by
  let X := good dim Ω Z hΩ φ P d₁
  let Y := good dim Ω Z hΩ φ P d₂
  let W := good dim Ω Z hΩ φ P d₃
  let r₁ := corrected dim Ω Z hΩ φ P d₁
  let r₂ := corrected dim Ω Z hΩ φ P d₂
  let r₃ := corrected dim Ω Z hΩ φ P d₃
  let B := negative dim Ω (el (r₁ * r₂ * r₃))
  let T := goodFailure dim Ω Z r₁ r₂ r₃ X Y W
  have hXp := good_pos dim Ω Z hΩ φ P d₁
  have hYp := good_pos dim Ω Z hΩ φ P d₂
  have hWp := good_pos dim Ω Z hΩ φ P d₃
  have hBp := negative_sign_box dim Ω Z (r₁ * r₂ * r₃)
  have hXY := (pos_commute dim Ω Z hXp hYp).eq
  have hXW := (pos_commute dim Ω Z hXp hWp).eq
  have hYW := (pos_commute dim Ω Z hYp hWp).eq
  have hT₁ : T = (B * Y * W) * X := by
    change (B * X * Y) * W = _
    calc
      _ = B * (X * Y) * W := by noncomm_ring
      _ = B * Y * (X * W) := by rw [hXY]; noncomm_ring
      _ = _ := by rw [hXW]; noncomm_ring
  have hT₂ : T = (B * X * W) * Y := by
    change (B * X * Y) * W = _
    rw [mul_assoc (B * X) Y W, hYW, ← mul_assoc]
  have hT₃ : T = (B * X * Y) * W := rfl
  have htFix (s : G) (hs : s ∈ P) : act s T = T := by
    have hr₁ : act s (el r₁) = el r₁ := d₁.signFixed s hs
    have hr₂ : act s (el r₂) = el r₂ := d₂.signFixed s hs
    have hr₃ : act s (el r₃) = el r₃ := d₃.signFixed s hs
    have hR : act s (el (r₁ * r₂ * r₃)) = el (r₁ * r₂ * r₃) := by
      simp only [signElement_mul, (act s).map_mul, hr₁, hr₂, hr₃]
    have hB : act s B = B := by
      change act s (negative dim Ω (el (r₁ * r₂ * r₃))) = _
      unfold negative
      rw [action_smul, (act s).map_sub, (act s).map_one, hR]
      rfl
    have hX : act s X = X := d₁.goodFixed s hs
    have hY : act s Y = Y := d₂.goodFixed s hs
    have hW : act s W = W := d₃.goodFixed s hs
    change act s (B * X * Y * W) = _
    rw [(act s).map_mul, (act s).map_mul, (act s).map_mul, hB, hX, hY, hW]
    rfl
  have h₁ := conditional_disagreement_on_good dim Ω Z φ hΩ P d₁.pred d₁.line d₁.plane
    d₁.planeBound d₁.planeExpectation (pos_mul dim Ω Z (pos_mul dim Ω Z hBp hYp) hWp)
    hT₁ htFix d₁.signFixed
  have h₂ := conditional_disagreement_on_good dim Ω Z φ hΩ P d₂.pred d₂.line d₂.plane
    d₂.planeBound d₂.planeExpectation (pos_mul dim Ω Z (pos_mul dim Ω Z hBp hXp) hWp)
    hT₂ htFix d₂.signFixed
  have h₃ := conditional_disagreement_on_good dim Ω Z φ hΩ P d₃.pred d₃.line d₃.plane
    d₃.planeBound d₃.planeExpectation (pos_mul dim Ω Z (pos_mul dim Ω Z hBp hXp) hYp)
    hT₃ htFix d₃.signFixed
  have h := corrected_parity_le dim Ω Z d₁.pred d₂.pred d₃.pred r₁ r₂ r₃ hRaw
    (good_isEvent dim Ω Z hΩ φ P d₁) (good_isEvent dim Ω Z hΩ φ P d₂)
    (good_isEvent dim Ω Z hΩ φ P d₃) hXp hYp hWp h₁ h₂ h₃
  have hM₁ := good_compl_mass dim Ω Z hΩ φ P d₁
  have hM₂ := good_compl_mass dim Ω Z hΩ φ P d₂
  have hM₃ := good_compl_mass dim Ω Z hΩ φ P d₃
  exact h.trans (by linarith only [hM₁, hM₂, hM₃])

end Papers.LowTotalDegree.BCSHalting.TracialInvariantMajorityStep
