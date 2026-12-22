import Section8TracialRows
import Papers.LowTotalDegree.BCSHalting.TracialSignSeparation

/-! Application of the existing tracial sign separation to the
root-generated line stabilizers in the actual abstract group. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8TracialSeparation

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows
open BinaryLinearElementary
open AbstractBinarySpanAngle TracialUnitaryQuotient
open TracialCenterInvariantL2
open TracialCenterHamming TracialHilbertAction Section8TracialOrbit
open Section8TracialRows
open TracialSignIndicators TracialSignSeparation TracialCenterCodeSeparation
open HilbertSubgroupProjection CorrectedCodeMatrixAction

variable {I A G : Type} [Fintype I] [DecidableEq I] [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "V" => Columns (I := I)
local notation "S" => Signs dim Ω Z
local notation "el" => signElement dim Ω Z
local notation "P" => spanStabilizer B

set_option maxHeartbeats 1600000 in
-- Both centered indicator means come from ergodicity on the chosen center.
theorem separated_from_one
    (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := G) dim Ω Z φ)
    (hAngle : Angle B dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed B dim Ω Z φ base h) (hNe : h ≠ 1)
    {b : V} (hB : b ≠ 0) (hDistinct : base ≠ b) (hSum : base + b ≠ 0)
    (hCode : orbit B dim Ω Z φ hPres hb h base * orbit B dim Ω Z φ hPres hb h b =
      orbit B dim Ω Z φ hPres hb h (base + b)) :
    |hamming dim Ω Z h 1 - 1 / 2| ≤ 1 / 10000 := by
  let U := tracialIso dim Ω φ
  let f := orbit B dim Ω Z φ hPres hb h
  let p (x : S) := mass dim Ω (negative dim Ω (el x))
  let y := f b
  have ha : f base = h := orbit_base B dim Ω Z φ hPres hb h
  have hsum : f (base + b) = h * y := by
    change f base * f b = f (base + b) at hCode
    rw [ha] at hCode
    exact hCode.symm
  have hdisj : line base ⊓ line b = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    rcases mem_line.mp hx.1 with he | he
    · exact he
    · have hx' := mem_line.mp hx.2
      rcases hx' with hz | hz
      · exact hz
      · exact (hDistinct (he.symm.trans hz)).elim
  have hθ := hAngle (line base) (line b)
    ((finrank_line_le _).trans (by norm_num)) ((finrank_line_le _).trans (by norm_num))
  rw [hdisj, spanStabilizer_bot B] at hθ
  have hMean (x : S) := center_project_eq_mean dim Ω Z φ hPres hErg
    hd (negative_sign_event dim Ω Z x) (negative_mem_center dim Ω Z x)
  have hNontrivial : el h ≠ 1 := by
    intro he
    apply hNe (signElement_injective dim Ω Z _)
    rw [he, signElement_one]
  have hY : ∀ g ∈ P (line b), φ g * y.val * (φ g)⁻¹ = y.val :=
    orbit_fixed B dim Ω Z φ hPres hb h hh b
  let N := TracialBinaryOrbit.columnMatrix hb b hB
  let M := TracialBinaryOrbit.columnMatrix hb (base + b) hSum
  have hBconj : φ (B.hom N) * h.val * (φ (B.hom N))⁻¹ = y.val :=
    (congrArg Subtype.val (orbit_of_transport B dim Ω Z φ hPres hb h hh N
      (TracialBinaryOrbit.columnMatrix_spec hb b hB))).symm
  have hCconj : φ (B.hom M) * h.val * (φ (B.hom M))⁻¹ = (h * y).val := by
    have hC := orbit_of_transport B dim Ω Z φ hPres hb h hh M
      (TracialBinaryOrbit.columnMatrix_spec hb (base + b) hSum)
    change f (base + b) = _ at hC
    rw [hsum] at hC
    exact (congrArg Subtype.val hC).symm
  have hSame := (negative_mass_eq_of_conj dim Ω Z φ hPres h y (B.hom N) hBconj).symm
  have hProd := (negative_mass_eq_of_conj dim Ω Z φ hPres h (h * y) (B.hom M) hCconj).symm
  rw [signElement_mul] at hProd
  have hg := exact_sign_separation dim Ω (fixed U (P (line base))) (fixed U (P (line b)))
    (fixed U ⊤) hd (signElement_star dim Ω Z h) (signElement_self dim Ω Z h)
    (signElement_star dim Ω Z y) (signElement_self dim Ω Z y) hNontrivial
    (fixed_anti U le_top) (fixed_anti U le_top) (hMean h) (hMean y)
    (negative_fixed dim Ω Z φ hPres _ h hh) (negative_fixed dim Ω Z φ hPres _ y hY)
    hSame hProd hθ
  simpa only [hamming, mul_one] using hg

set_option maxHeartbeats 1700000 in
-- Apply single-word separation to the product of two actual codeword signs.
theorem separated_codewords
    (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := G) dim Ω Z φ)
    (hAngle : Angle B dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    {base : V} (hb : base ≠ 0) (x y : S)
    (hx : Fixed B dim Ω Z φ base x) (hy : Fixed B dim Ω Z φ base y) (hne : x ≠ y)
    {b : V} (hB : b ≠ 0) (hDistinct : base ≠ b) (hSum : base + b ≠ 0)
    (hxCode : orbit B dim Ω Z φ hPres hb x base * orbit B dim Ω Z φ hPres hb x b =
      orbit B dim Ω Z φ hPres hb x (base + b))
    (hyCode : orbit B dim Ω Z φ hPres hb y base * orbit B dim Ω Z φ hPres hb y b =
      orbit B dim Ω Z φ hPres hb y (base + b)) :
    |hamming dim Ω Z x y - 1 / 2| ≤ 1 / 10000 := by
  let f := orbit B dim Ω Z φ hPres hb
  let C := TracialInvariantSignCorrection.conjugateSign dim Ω Z φ hPres
  have hxy : Fixed B dim Ω Z φ base (x * y) := by
    intro g hg
    have hX : C g x = x := Subtype.ext (hx g hg)
    have hY : C g y = y := Subtype.ext (hy g hg)
    have hMulC : C g (x * y) = C g x * C g y := TracialBinaryOrbit.conj_mul_sign dim Ω Z φ hPres g x y
    exact congrArg Subtype.val (hMulC.trans (congrArg₂ (· * ·) hX hY))
  have hOne : x * y ≠ 1 := by
    intro he
    have hw := congrArg (fun z : S => z * y) he
    have hyy : y * y = 1 := Subtype.ext
      (TracialCenterSignModule.sign_square dim (Ω : Filter ℕ) Z y.property)
    change (x * y) * y = 1 * y at hw
    rw [mul_assoc, hyy, mul_one, one_mul] at hw
    exact hne hw
  have hMul (v : V) : f (x * y) v = f x v * f y v := by
    by_cases hv : v = 0
    · subst v
      simp only [f, orbit_zero, mul_one]
    · dsimp [f]
      rw [orbit_eq_of_nonzero B dim Ω Z φ hPres hb (x*y) hv,
        orbit_eq_of_nonzero B dim Ω Z φ hPres hb x hv, orbit_eq_of_nonzero B dim Ω Z φ hPres hb y hv,
        TracialBinaryOrbit.conj_mul_sign]
  have hCode : f (x * y) base * f (x * y) b = f (x * y) (base + b) := by
    rw [hMul, hMul, hMul]
    calc
      _ = (f x base * f x b) * (f y base * f y b) := by ac_rfl
      _ = _ := by rw [hxCode, hyCode]
  have hsep := separated_from_one B dim Ω Z φ hPres hAngle hErg hd hb (x * y) hxy hOne
    hB hDistinct hSum hCode
  simpa only [hamming, mul_one] using hsep

end HaltingLCS.SpectralRoots.Section8TracialSeparation
