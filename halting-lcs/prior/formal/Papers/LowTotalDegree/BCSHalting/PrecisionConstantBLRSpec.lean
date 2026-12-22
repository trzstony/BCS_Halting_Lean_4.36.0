module

public import Papers.LowTotalDegree.BCSHalting.TracialConcreteListSpec
public import Papers.LowTotalDegree.BCSHalting.TracialRoundedGateOperator
import Mathlib.Tactic

/-! BLR correction and separation may be proved for the constant
free-ring action. The identical binary orbit and the fixed-sign
transfer then give the full germ-code finite-list specification. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionConstantBLRSpec

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryLinearElementary
open TracialCenterInvariantL2 TracialBLRModule TracialFiniteCodeLists
open TracialUnitaryQuotient (GroupQuotient)
open CorrectedCodeMatrixAction BinaryCoordinateStabilizer TracialBinaryOrbit
open TracialInvariantSignCorrection

variable {I A B : Type} [Fintype I] [DecidableEq I] [Ring A] [Ring B] [CharP A 2] [CharP B 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (φ : elementary I B →* GroupQuotient (Ω : Filter ℕ) dim)
variable (ψ : elementary I A →* elementary I B)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "S" => Signs dim Ω Z
local notation "baseφ" => φ.comp ψ
local notation "V" => Columns (I := I)
local notation "e[" k "]" => (Pi.single k (1 : ZMod 2) : V)

omit [CharP A 2] [CharP B 2] in
include hPres in
theorem constant_preserves : PreservesSigns dim Ω Z baseφ :=
  fun g z hz => hPres (ψ g) z hz

local notation "basePres" => constant_preserves dim Ω Z φ ψ hPres

theorem same_orbit
    (hGL : ∀ M : (Matrix I I (ZMod 2))ˣ, ψ (binaryGL M) = binaryGL M)
    {e : V} (he : e ≠ 0) (z : S) (b : V) :
    orbit dim Ω Z baseφ basePres he z b = orbit dim Ω Z φ hPres he z b := by
  unfold orbit
  by_cases hb : b = 0
  · simp only [dite_eq_left hb]
  · simp only [dite_eq_right hb]
    apply Subtype.ext
    change φ (ψ (binaryGL (columnMatrix he b hb))) * z.val *
      (φ (ψ (binaryGL (columnMatrix he b hb))))⁻¹ =
        φ (binaryGL (columnMatrix he b hb)) * z.val *
          (φ (binaryGL (columnMatrix he b hb)))⁻¹
    rw [hGL]

theorem fixed_restrict (k : I) (hDown : (fixColumn (A := A) k).map ψ ≤ fixColumn (A := B) k)
    (z : S) (h : Fixed dim Ω Z φ e[k] z) :
    Fixed dim Ω Z baseφ e[k] z := by
  intro g hg
  rw [line_fixColumn] at hg
  have hh : ψ g ∈ fixColumn (A := B) k := hDown ⟨g, hg, rfl⟩
  rw [← line_fixColumn] at hh
  exact h (ψ g) hh

variable (hCard : 4 ≤ Fintype.card I) (k : I)
local notation "C₀" => Code dim Ω Z baseφ basePres hCard
local notation "C₁" => Code dim Ω Z φ hPres hCard

set_option maxHeartbeats 1700000 in
-- Compare corrected finite and germ codes in their common tracial sign algebra.
-- No correction lemma is used over the full germ ring.
theorem exists_full_code_of_constant_code
    (hGL : ∀ M : (Matrix I I (ZMod 2))ˣ, ψ (binaryGL M) = binaryGL M)
    (hUp : ∀ z : S, Fixed dim Ω Z baseφ e[k] z → Fixed dim Ω Z φ e[k] z)
    (c : C₀) :
    ∃ c' : C₁, signAt dim Ω Z φ hPres hCard k c' = signAt dim Ω Z baseφ basePres hCard k c := by
  let z := signAt dim Ω Z baseφ basePres hCard k c
  have hFixed := hUp z (fixed_signAt dim Ω Z baseφ basePres hCard k c)
  have hAdd (a b : V) : orbit dim Ω Z φ hPres (basis_ne_zero k) z a *
      orbit dim Ω Z φ hPres (basis_ne_zero k) z b =
        orbit dim Ω Z φ hPres (basis_ne_zero k) z (a + b) := by
    simpa only [same_orbit dim Ω Z φ ψ hPres hGL] using
      orbit_signAt_add dim Ω Z baseφ basePres hCard k c a b
  exact ⟨codeOfSign dim Ω Z φ hPres hCard k z hFixed hAdd,
    signAt_codeOfSign dim Ω Z φ hPres hCard k z hFixed hAdd⟩

set_option maxHeartbeats 1700000 in
-- Compare corrected finite and germ codes in their common tracial sign algebra.
theorem exists_constant_code_of_full_code
    (hGL : ∀ M : (Matrix I I (ZMod 2))ˣ, ψ (binaryGL M) = binaryGL M)
    (hDown : (fixColumn (A := A) k).map ψ ≤ fixColumn (A := B) k) (c : C₁) :
    ∃ c' : C₀, signAt dim Ω Z baseφ basePres hCard k c' = signAt dim Ω Z φ hPres hCard k c := by
  let z := signAt dim Ω Z φ hPres hCard k c
  have hFixed := fixed_restrict dim Ω Z φ ψ k hDown z (fixed_signAt dim Ω Z φ hPres hCard k c)
  have hAdd (a b : V) : orbit dim Ω Z baseφ basePres (basis_ne_zero k) z a *
      orbit dim Ω Z baseφ basePres (basis_ne_zero k) z b =
        orbit dim Ω Z baseφ basePres (basis_ne_zero k) z (a + b) := by
    simpa only [same_orbit dim Ω Z φ ψ hPres hGL] using
      orbit_signAt_add dim Ω Z φ hPres hCard k c a b
  exact ⟨codeOfSign dim Ω Z baseφ basePres hCard k z hFixed hAdd,
    signAt_codeOfSign dim Ω Z baseφ basePres hCard k z hFixed hAdd⟩

set_option maxHeartbeats 3000000 in
-- Both codes have exactly the same evaluated signs. Reuse the original
-- finite defect and correction estimates verbatim.
def lift_spec (D : Spec dim Ω Z C₀)
    (hD : D.code = signCode dim Ω Z baseφ basePres hCard k)
    (hGL : ∀ M : (Matrix I I (ZMod 2))ˣ, ψ (binaryGL M) = binaryGL M)
    (hDown : (fixColumn (A := A) k).map ψ ≤ fixColumn (A := B) k)
    (hUp : ∀ z : S, Fixed dim Ω Z baseφ e[k] z → Fixed dim Ω Z φ e[k] z) :
    Spec dim Ω Z C₁ where
  code := signCode dim Ω Z φ hPres hCard k
  defect := D.defect
  limitDefect := D.limitDefect
  defect_nonneg := D.defect_nonneg
  defect_zero := D.defect_zero
  defect_limit := D.defect_limit
  limitDefect_zero := by
    intro c
    obtain ⟨c', hc⟩ := exists_constant_code_of_full_code dim Ω Z φ ψ hPres hCard k hGL hDown c
    change D.limitDefect (signAt dim Ω Z φ hPres hCard k c) = 0
    rw [← hc]
    have h := D.limitDefect_zero c'
    rwa [hD] at h
  sep := by
    intro a b hab
    obtain ⟨a', ha⟩ := exists_constant_code_of_full_code dim Ω Z φ ψ hPres hCard k hGL hDown a
    obtain ⟨b', hb⟩ := exists_constant_code_of_full_code dim Ω Z φ ψ hPres hCard k hGL hDown b
    have hab' : a' ≠ b' := by
      intro h
      apply hab (signAt_injective dim Ω Z φ hPres hCard k _)
      exact ha.symm.trans ((congrArg _ h).trans hb)
    change _ ≤ TracialCenterHamming.hamming dim Ω Z
      (signAt dim Ω Z φ hPres hCard k a) (signAt dim Ω Z φ hPres hCard k b)
    rw [← ha, ← hb]
    have h := D.sep a' b' hab'
    rwa [hD] at h
  K := D.K
  K_nonneg := D.K_nonneg
  correct := by
    intro z
    obtain ⟨c₀, hc₀⟩ := D.correct z
    obtain ⟨c₁, hc₁⟩ := exists_full_code_of_constant_code dim Ω Z φ ψ hPres hCard k hGL hUp c₀
    refine ⟨c₁, ?_⟩
    change TracialCenterHamming.hamming dim Ω Z z (signAt dim Ω Z φ hPres hCard k c₁) ≤ _
    rw [hc₁]
    rwa [hD] at hc₀
  cutoff := D.cutoff
  cutoff_pos := D.cutoff_pos
  cutoff_small := D.cutoff_small

end Papers.LowTotalDegree.BCSHalting.PrecisionConstantBLRSpec
