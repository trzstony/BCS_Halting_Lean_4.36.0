module

public import Papers.LowTotalDegree.BCSHalting.BinaryPointwiseSpanFixer
public import Papers.LowTotalDegree.BCSHalting.BinaryBLRRows
public import Papers.LowTotalDegree.BCSHalting.BinarySpanCovariance
public import Papers.LowTotalDegree.BCSHalting.TracialInvariantSignCorrection
import Mathlib.Tactic

/-! The choice-independent orbit signs on the actual binary columns, with their
line fixedness, covariance and uniform independent-pair defect. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBinaryOrbit

open Filter Matrix CenterSignRounding TracialUnitaryQuotient
open BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary BinarySpanAngle
open BinaryPointwiseSpanFixer BinaryFrameTransitivity BinarySpanCovariance BinaryBLRRows
open CorrectedCodeMatrixAction TracialCenterInvariantL2 TracialCenterHamming
open TracialInvariantSignCorrection

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "V" => Columns (I := I)
local notation "M₂" => (Matrix I I (ZMod 2))ˣ
local notation "S" => Signs dim Ω Z
local notation "P" => spanStabilizer (I := I) (A := A)
local notation "C[" ψ "," hψ "]" => conjugateSign (G := elementary I A) dim Ω Z ψ hψ
local notation "hdist" => hamming dim Ω Z
local notation "k" => binaryGL (I := I) (A := A)

def Fixed (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim) (a : V) (h : S) : Prop :=
  ∀ g ∈ P (line a), φ g * h.val * (φ g)⁻¹ = h.val

section GenericAction

variable {G : Type} [Group G] (ψ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hψ : PreservesSigns dim Ω Z ψ)

local notation "C₀" => conjugateSign dim Ω Z ψ hψ

theorem conj_one (x : S) : C₀ 1 x = x := by
  apply Subtype.ext
  change ψ 1 * x.val * (ψ 1)⁻¹ = x.val
  rw [map_one, one_mul, inv_one, mul_one]

theorem conj_unit (g : G) : C₀ g (1 : S) = 1 := by
  apply Subtype.ext
  change ψ g * 1 * (ψ g)⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

theorem conj_mul_group (g r : G) (x : S) : C₀ (g * r) x = C₀ g (C₀ r x) := by
  apply Subtype.ext
  change ψ (g * r) * x.val * (ψ (g * r))⁻¹ =
    ψ g * (ψ r * x.val * (ψ r)⁻¹) * (ψ g)⁻¹
  rw [map_mul]
  group

theorem conj_mul_sign (g : G) (x y : S) : C₀ g (x * y) = C₀ g x * C₀ g y := by
  apply Subtype.ext
  change ψ g * (x.val * y.val) * (ψ g)⁻¹ =
    (ψ g * x.val * (ψ g)⁻¹) * (ψ g * y.val * (ψ g)⁻¹)
  group

end GenericAction

def columnMatrix {b₀ : V} (hb₀ : b₀ ≠ 0) (a : V) (ha : a ≠ 0) : M₂ :=
  Classical.choose (nonzero_transitive (a := b₀) (b := a) hb₀ ha)

theorem columnMatrix_spec {b₀ : V} (hb₀ : b₀ ≠ 0) (a : V) (ha : a ≠ 0) :
    linearOfUnit (columnMatrix hb₀ a ha) b₀ = a :=
  Classical.choose_spec (nonzero_transitive (a := b₀) (b := a) hb₀ ha)

def orbit (ψ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hψ : PreservesSigns (G := elementary I A) dim Ω Z ψ)
    {b₀ : V} (hb₀ : b₀ ≠ 0) (x : S) (a : V) : S := by
  classical
  exact if ha : a = 0 then 1 else
    conjugateSign (G := elementary I A) dim Ω Z ψ hψ (k (columnMatrix hb₀ a ha)) x

set_option maxHeartbeats 800000 in
-- Compare the actual matrix transports inside the tracial sign algebra.
theorem orbit_of_transport (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (M : M₂) {a : V}
    (hM : linearOfUnit M base = a) : orbit dim Ω Z φ hPres hb h a = C[φ, hPres] (k M) h := by
  have ha : a ≠ 0 := by
    intro ha
    apply hb
    apply (linearOfUnit M).injective
    rw [hM, ha, map_zero]
  let N := columnMatrix hb a ha
  have hN : linearOfUnit N base = a := columnMatrix_spec hb a ha
  let R := M⁻¹ * N
  have hR : linearOfUnit R base = base := by
    rw [show R = M⁻¹ * N from rfl, linearOfUnit_mul, hN, ← hM, linearOfUnit_inv_apply]
  have hkR : k R ∈ P (line base) := by
    apply pointwise_mem_spanStabilizer
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hR]
  have hhR : C[φ, hPres] (k R) h = h := Subtype.ext (hh _ hkR)
  have hNR : N = M * R := by dsimp [R]; group
  unfold orbit
  rw [dite_eq_right ha]
  change C[φ, hPres] (k N) h = _
  rw [hNR, map_mul, conj_mul_group, hhR]

theorem orbit_zero (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) : orbit dim Ω Z φ hPres hb h 0 = 1 := dite_eq_left rfl

theorem orbit_base (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) :
    orbit dim Ω Z φ hPres hb h base = h := by
  rw [orbit_of_transport dim Ω Z φ hPres hb h hh 1 (linearOfUnit_one _), map_one, conj_one]

theorem orbit_covariant (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (M : M₂) (a : V) :
    C[φ, hPres] (k M) (orbit dim Ω Z φ hPres hb h a) =
      orbit dim Ω Z φ hPres hb h (linearOfUnit M a) := by
  by_cases ha : a = 0
  · subst a
    rw [map_zero, orbit_zero, conj_unit]
  · let N := columnMatrix hb a ha
    have hN : linearOfUnit N base = a := columnMatrix_spec hb a ha
    rw [orbit_of_transport dim Ω Z φ hPres hb h hh N hN,
      orbit_of_transport dim Ω Z φ hPres hb h hh (M * N) (by rw [linearOfUnit_mul, hN]),
      map_mul, conj_mul_group]

theorem orbit_fixed (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (a : V) :
    Fixed dim Ω Z φ a (orbit dim Ω Z φ hPres hb h a) := by
  intro g hg
  change (C[φ, hPres] g (orbit dim Ω Z φ hPres hb h a)).val = _
  congr 1
  by_cases ha : a = 0
  · subst a
    rw [orbit_zero, conj_unit]
  · let M := columnMatrix hb a ha
    have hM : linearOfUnit M base = a := columnMatrix_spec hb a ha
    rw [orbit_of_transport dim Ω Z φ hPres hb h hh M hM]
    rw [← hM, line, line_stabilizer_covariance] at hg
    obtain ⟨s, hs, hgs⟩ := hg
    change k M * s * (k M)⁻¹ = g at hgs
    have hcomm : g * k M = k M * s := by rw [← hgs]; group
    rw [← conj_mul_group, hcomm, conj_mul_group]
    exact congrArg (C[φ, hPres] (k M)) (Subtype.ext (hh s hs))

def pred (ψ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hψ : PreservesSigns (G := elementary I A) dim Ω Z ψ)
    {b₀ : V} (hb₀ : b₀ ≠ 0) (x : S) (a v : V) : S :=
  orbit dim Ω Z ψ hψ hb₀ x v * orbit dim Ω Z ψ hψ hb₀ x (v + a)

def defect (ψ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hψ : PreservesSigns (G := elementary I A) dim Ω Z ψ)
    {b₀ : V} (hb₀ : b₀ ≠ 0) (x : S) (a b : V) : ℝ :=
  hdist (orbit dim Ω Z ψ hψ hb₀ x a * orbit dim Ω Z ψ hψ hb₀ x b)
    (orbit dim Ω Z ψ hψ hb₀ x (a + b))

set_option maxHeartbeats 1000000 in
-- Rewrite both transported pairs in the actual tracial sign metric.
theorem defect_uniform (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) {a b v w : V}
    (h₁ : LinearIndependent (ZMod 2) ![a, b]) (h₂ : LinearIndependent (ZMod 2) ![v, w]) :
    defect dim Ω Z φ hPres hb h v w = defect dim Ω Z φ hPres hb h a b := by
  obtain ⟨M, hM⟩ := frame_transitive ![a, b] ![v, w] h₁ h₂
  have hMa : linearOfUnit M a = v := hM 0
  have hMb : linearOfUnit M b = w := hM 1
  have hMs : linearOfUnit M (a + b) = v + w := by rw [map_add, hMa, hMb]
  unfold defect
  let f := orbit dim Ω Z φ hPres hb h
  change hdist (f v * f w) (f (v + w)) = hdist (f a * f b) (f (a + b))
  calc
    _ = hdist (C[φ, hPres] (k M) (f a * f b)) (C[φ, hPres] (k M) (f (a + b))) := by
      rw [conj_mul_sign, orbit_covariant dim Ω Z φ hPres hb h hh M a,
        orbit_covariant dim Ω Z φ hPres hb h hh M b,
        orbit_covariant dim Ω Z φ hPres hb h hh M (a + b), hMa, hMb, hMs]
    _ = _ := conjugate_hamming dim Ω Z φ hPres _ _ _

end Papers.LowTotalDegree.BCSHalting.TracialBinaryOrbit
