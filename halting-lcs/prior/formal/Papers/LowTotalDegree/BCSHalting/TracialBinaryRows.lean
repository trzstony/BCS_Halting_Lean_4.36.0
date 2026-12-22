module

public import Papers.LowTotalDegree.BCSHalting.TracialBinaryOrbit
public import Papers.LowTotalDegree.BCSHalting.TracialWeakBoundAssembly
public import Papers.LowTotalDegree.BCSHalting.TracialCenterMajorityNear
public import Papers.LowTotalDegree.BCSHalting.TracialCenterPredictionAngle
public import Papers.LowTotalDegree.BCSHalting.TracialConditionalGoodFixed
public import Papers.LowTotalDegree.BCSHalting.TracialInvariantMajorityStep
import Mathlib.Tactic

/-! The actual binary-column prediction rows, their common conditional mean,
and their two line/plane exception estimates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBinaryRows

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinarySpanTransport
open BinaryLinearElementary BinarySpanAngle BinarySpanStabilizers BinaryFrameTransitivity
open BinaryPointwiseSpanFixer BinarySpanCovariance
open CorrectedCodeMatrixAction TracialCenterInvariantL2 TracialCenterHamming
open TracialUnitaryQuotient TracialBinaryOrbit BinaryBLRRows TracialInvariantSignCorrection
open TracialDenseBounds TracialMatrixQuotient TracialHilbertAction
open TracialQuotientAction TracialSignIndicators
open TracialCenterMeanCoefficients TracialCenterCanonicalSign TracialCenterSpectralCovariance
open TracialCenterPlaneMargin TracialCenterPredictionAngle TracialConditionalGoodFixed
open TracialCenterMajorityNear TracialCenterCodeSeparation
open TracialWeakBoundAssembly TracialCenterWeakMask HilbertSubgroupProjection

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)

local notation "V" => Columns (I := I)
local notation "Span" => Submodule (ZMod 2) V
local notation "M₂" => (Matrix I I (ZMod 2))ˣ
local notation "S" => Signs dim Ω Z
local notation "P" => spanStabilizer (I := I) (A := A)
local notation "C[" ψ "," hp "]" => conjugateSign (G := elementary I A) dim Ω Z ψ hp
local notation "el" => signElement dim Ω Z
local notation "sv" => signVector dim Ω Z
local notation "U[" ψ "]" => tracialIso (G := elementary I A) dim Ω ψ
local notation "hdist" => hamming dim Ω Z
local notation "k" => binaryGL (I := I) (A := A)
def meanValue (ξ : (Ω : Filter ℕ) ≤ atTop)
    (ψ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (D : Span) (x : E dim Ω) : E dim Ω :=
  TracialConditionalExpectation.expectation dim Ω ξ (ψ.comp (P D).subtype) x

local notation "mean[" ξ "," ψ "]" => meanValue dim Ω ξ ψ

variable {base : V} (hb : base ≠ 0) (h : S)

local notation "f[" ψ "," hp "," b₀ "," x "]" => orbit dim Ω Z ψ hp b₀ x
local notation "row[" ψ "," hp "," b₀ "," x "]" => pred dim Ω Z ψ hp b₀ x
local notation "defect'[" ψ "," hp "," b₀ "," x "]" => defect dim Ω Z ψ hp b₀ x

theorem pred_fixed (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (a v : V) :
    ∀ g ∈ P (plane a v), φ g * (row[φ,hPres,hb,h] a v).val * (φ g)⁻¹ =
      (row[φ,hPres,hb,h] a v).val := by
  intro g hg
  have h₁ : C[φ,hPres] g (f[φ,hPres,hb,h] v) = f[φ,hPres,hb,h] v :=
    Subtype.ext (orbit_fixed dim Ω Z φ hPres hb h hh v g
    (spanStabilizer_anti (line_le_plane_right a v) hg))
  have h₂ : C[φ,hPres] g (f[φ,hPres,hb,h] (v + a)) = f[φ,hPres,hb,h] (v + a) := by
    apply Subtype.ext
    apply orbit_fixed dim Ω Z φ hPres hb h hh (v + a) g
    apply spanStabilizer_anti _ hg
    rw [← plane_shift a v]
    exact line_le_plane_right _ _
  exact congrArg Subtype.val (show
      C[φ,hPres] g (row[φ,hPres,hb,h] a v) = row[φ,hPres,hb,h] a v by
    unfold pred
    rw [conj_mul_sign, h₁, h₂])

include hPres in
theorem signVector_fixed (x : S) (D : Span)
    (hx : ∀ g ∈ P D, φ g * x.val * (φ g)⁻¹ = x.val) :
    sv x ∈ fixed U[φ] (P D) := by
  intro g hg
  rw [signVector_conj dim Ω Z φ g x hPres]
  exact congrArg sv (Subtype.ext (hx g hg))

include hPres in
theorem projected_coefficients (D : Span) (x : S) :
    ∃ t : ∀ i, J i → ℝ, ∃ ht : ∀ i j, |t i j| ≤ 1,
      mean[hΩ,φ] D (el x) = q dim Ω (ofCoefficients dim Z t ht) := by
  obtain ⟨Y, t, ht, hLoc, hMean⟩ := projected_sign_coefficients dim Ω Z φ hΩ hPres (P D) x
  refine ⟨t, ht, hMean.symm.trans ?_⟩
  exact congrArg (q dim (Ω : Filter ℕ))
    (Subtype.ext (funext hLoc))

theorem coe_mean (D : Span) (x : S) :
    coeL2 dim Ω (mean[hΩ,φ] D (el x)) = expectation U[φ] (P D) (sv x) := by
  rw [meanValue, TracialConditionalExpectation.coe_expectation]
  change HilbertFixedProjection.expectation ((action dim Ω φ).comp (P D).subtype) (sv x) = _
  rw [subgroup_projection_eq dim Ω φ (P D)]

theorem pred_disagreement (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) {a v b c : V}
    (ha : a ≠ 0) (hv : v ∉ line a) (hbc : LinearIndependent (ZMod 2) ![b, c]) :
    hdist (row[φ,hPres,hb,h] a v) (f[φ,hPres,hb,h] a) = defect'[φ,hPres,hb,h] b c := by
  have he : v + (v + a) = a := by rw [← add_assoc, BinaryBLRRows.add_self, zero_add]
  change hdist (f[φ,hPres,hb,h] v * f[φ,hPres,hb,h] (v + a)) (f[φ,hPres,hb,h] a) =
    defect'[φ,hPres,hb,h] b c
  calc
    _ = defect'[φ,hPres,hb,h] v (v + a) := by unfold defect; rw [he]
    _ = _ := defect_uniform dim Ω Z φ hPres hb h hh hbc (alternate_pred_pair ha hv)

set_option maxHeartbeats 850000 in
-- Compare orbit predictions by an element of the actual line stabilizer.
theorem common_line_mean (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) {a v w : V}
    (ha : a ≠ 0) (hv : v ∉ line a) (hw : w ∉ line a) :
    mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)) =
      mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a w)) := by
  obtain ⟨M, hMa, hMv⟩ := fixes_first_frame_transitive
    (independent_of_notMem_line ha hv) (independent_of_notMem_line ha hw)
  have hMva : linearOfUnit M (v + a) = w + a := by rw [map_add, hMa, hMv]
  have hMembership : k M ∈ P (line a) := by
    apply pointwise_mem_spanStabilizer
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hMa]
  have hConj : C[φ,hPres] (k M) (row[φ,hPres,hb,h] a v) = row[φ,hPres,hb,h] a w := by
    unfold pred
    rw [conj_mul_sign, orbit_covariant dim Ω Z φ hPres hb h hh M v,
      orbit_covariant dim Ω Z φ hPres hb h hh M (v + a), hMv, hMva]
  have hSC : U[φ] (k M) (sv (row[φ,hPres,hb,h] a v)) =
    sv (C[φ,hPres] (k M) (row[φ,hPres,hb,h] a v)) :=
    signVector_conj dim Ω Z φ (k M) (row[φ,hPres,hb,h] a v) hPres
  apply TracialConditionalExpectation.coeL2_injective dim Ω
  rw [coe_mean, coe_mean, ← hConj, ← hSC, ← subgroup_projection_eq dim Ω φ (P (line a))]
  exact (HilbertFixedProjection.expectation_absorbs ((action dim Ω φ).comp (P (line a)).subtype)
    ⟨k M, hMembership⟩ (sv (row[φ,hPres,hb,h] a v))).symm

def Angle : Prop :=
  ∀ X Y : Span, Module.finrank (ZMod 2) X ≤ 2 → Module.finrank (ZMod 2) Y ≤ 2 →
    ‖(expectation U[φ] (P X)).comp (expectation U[φ] (P Y)) -
      expectation U[φ] (P (X ⊓ Y))‖ ≤ 1 / 10000

def pairFailure (ψ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hψ : PreservesSigns (G := elementary I A) dim Ω Z ψ)
    {b₀ : V} (hb₀ : b₀ ≠ 0) (x : S) (v w : V) : S :=
  orbit dim Ω Z ψ hψ hb₀ x v * orbit dim Ω Z ψ hψ hb₀ x w *
    orbit dim Ω Z ψ hψ hb₀ x (v + w)

theorem pairFailure_fixed (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (v w : V) :
    ∀ g ∈ P (plane v w), φ g * (pairFailure dim Ω Z φ hPres hb h v w).val * (φ g)⁻¹ =
      (pairFailure dim Ω Z φ hPres hb h v w).val := by
  intro g hg
  have h₁ : C[φ,hPres] g (f[φ,hPres,hb,h] v) = f[φ,hPres,hb,h] v :=
    Subtype.ext (orbit_fixed dim Ω Z φ hPres hb h hh v g
    (spanStabilizer_anti (line_le_plane_left v w) hg))
  have h₂ : C[φ,hPres] g (f[φ,hPres,hb,h] w) = f[φ,hPres,hb,h] w :=
    Subtype.ext (orbit_fixed dim Ω Z φ hPres hb h hh w g
    (spanStabilizer_anti (line_le_plane_right v w) hg))
  have h₃ : C[φ,hPres] g (f[φ,hPres,hb,h] (v + w)) = f[φ,hPres,hb,h] (v + w) := Subtype.ext
    (orbit_fixed dim Ω Z φ hPres hb h hh (v + w) g
      (spanStabilizer_anti (line_le_of_mem (mem_plane.mpr (Or.inr (Or.inr (Or.inr rfl))))) hg))
  exact congrArg Subtype.val (show C[φ,hPres] g (pairFailure dim Ω Z φ hPres hb h v w) = _ by
    unfold pairFailure
    rw [conj_mul_sign, conj_mul_sign, h₁, h₂, h₃])

theorem sign_sq (s : S) : s * s = 1 :=
  Subtype.ext (TracialCenterSignModule.sign_square dim (Ω : Filter ℕ) Z s.property)

theorem weak_product (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (a v w : V) :
    row[φ,hPres,hb,h] a v * row[φ,hPres,hb,h] a w =
      pairFailure dim Ω Z φ hPres hb h v w *
        pairFailure dim Ω Z φ hPres hb h (v + a) (w + a) := by
  have he : v + a + (w + a) = v + w := by
    rw [add_assoc v a, add_left_comm a w a, BinaryBLRRows.add_self, add_zero]
  unfold pred pairFailure
  rw [he]
  generalize f[φ,hPres,hb,h] v = x, f[φ,hPres,hb,h] w = y, f[φ,hPres,hb,h] (v + a) =
    z, f[φ,hPres,hb,h] (w + a) = t, f[φ,hPres,hb,h] (v + w) = r
  have hr := sign_sq dim Ω Z r
  calc
    _ = (x * y * (z * t)) * (r * r) := by rw [hr, mul_one]; ac_rfl
    _ = _ := by ac_rfl

theorem parity_product (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (a b v : V) :
    row[φ,hPres,hb,h] a v * row[φ,hPres,hb,h] b (a + v) * row[φ,hPres,hb,h] (a + b) v = 1 := by
  unfold pred
  rw [show a + v = v + a from add_comm a v, add_assoc v a b]
  generalize f[φ,hPres,hb,h] v = x, f[φ,hPres,hb,h] (v + a) = y,
    f[φ,hPres,hb,h] (v + (a + b)) = z
  calc
    _ = (x * x) * (y * y) * (z * z) := by ac_rfl
    _ = _ := by simp only [sign_sq, one_mul]

set_option maxHeartbeats 1500000 in
-- Supply all three actual span angles and both independent pair defects.
theorem weak_mass_actual (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed U[φ] ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hh : Fixed dim Ω Z φ base h) {b c a v w : V}
    (hbc : LinearIndependent (ZMod 2) ![b, c]) (ha : a ≠ 0)
    (hv : v ∉ line a) (hw : w ∉ plane a v) (hSmall : defect'[φ,hPres,hb,h] b c ≤ 1 / 100)
    (l : ∀ i, J i → ℝ) (hl : ∀ i j, |l i j| ≤ 1)
    (hMean : mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)) =
      q dim Ω (ofCoefficients dim Z l hl)) :
    mass dim Ω (weakEvent dim Ω Z hΩ l) ≤
      800 * (1 / 10000 : ℝ) ^ 2 * defect'[φ,hPres,hb,h] b c := by
  let e := pairFailure dim Ω Z φ hPres hb h v w
  let f₀ := pairFailure dim Ω Z φ hPres hb h (v + a) (w + a)
  have hMain := hAngle (plane a v) (plane a w) (finrank_plane_le _ _) (finrank_plane_le _ _)
  rw [inf_planes_eq_line hw] at hMain
  have hR := hAngle (line a) (plane v w) ((finrank_line_le _).trans (by norm_num))
    (finrank_plane_le _ _)
  rw [line_inf_plane_eq_bot ha hv hw, spanStabilizer_bot] at hR
  have hS := hAngle (line a) (plane (v + a) (w + a)) ((finrank_line_le _).trans (by norm_num))
    (finrank_plane_le _ _)
  rw [shifted_line_inf_plane_eq_bot ha hv hw, spanStabilizer_bot] at hS
  have hw' : w ∉ line a := fun hw' => hw (line_le_plane_left _ _ hw')
  have hMeanW : mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a w)) =
    q dim Ω (ofCoefficients dim Z l hl) := by
    rw [← common_line_mean dim Ω Z hΩ φ hPres hb h hh ha hv hw', hMean]
  obtain ⟨hE, hF⟩ := weak_independent_pairs hv hw
  have hME : mass dim Ω (negative dim Ω (el e)) = defect'[φ,hPres,hb,h] b c :=
    defect_uniform dim Ω Z φ hPres hb h hh hbc hE
  have hMF : mass dim Ω (negative dim Ω (el f₀)) = defect'[φ,hPres,hb,h] b c :=
    defect_uniform dim Ω Z φ hPres hb h hh hbc hF
  exact weak_bound_from_angles dim Ω Z hΩ φ hPres hErg hd
    (P (plane a v)) (P (plane a w)) (P (line a)) (P (plane v w)) (P (plane (v + a) (w + a)))
    (spanStabilizer_anti (line_le_plane_left _ _)) (spanStabilizer_anti (line_le_plane_left _ _))
    hMain hR hS _ _ e f₀
    (pred_fixed dim Ω Z φ hPres hb h hh a v) (pred_fixed dim Ω Z φ hPres hb h hh a w)
    (pairFailure_fixed dim Ω Z φ hPres hb h hh v w)
    (pairFailure_fixed dim Ω Z φ hPres hb h hh (v + a) (w + a))
    (weak_product dim Ω Z φ hPres hb h a v w) l hl hMean hMeanW
    (hamming_nonneg dim Ω Z _ _) hSmall hME hMF

set_option maxHeartbeats 1100000 in
-- Both coefficient representatives are bounded and come from bona fide subgroup means.
theorem row_piece (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed U[φ] ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hh : Fixed dim Ω Z φ base h) {b c a v : V} {W : Span}
    (hbc : LinearIndependent (ZMod 2) ![b, c]) (ha : a ≠ 0)
    (haW : a ∈ W) (hvW : v ∉ W) (hRank : Module.finrank (ZMod 2) W ≤ 2)
    (hI : 3 ≤ Fintype.card I) (hSmall : defect'[φ,hPres,hb,h] b c ≤ 1 / 100)
    (l : ∀ i, J i → ℝ) (hl : ∀ i j, |l i j| ≤ 1)
    (hMean : mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)) =
      q dim Ω (ofCoefficients dim Z l hl)) :
    ∃ d : TracialInvariantMajorityStep.Piece dim Ω Z hΩ φ (P W) (defect'[φ,hPres,hb,h] b c),
      d.pred = row[φ,hPres,hb,h] a v ∧ d.line = l := by
  have hLineW := line_le_of_mem haW
  have hv : v ∉ line a := fun hh => hvW (hLineW hh)
  have hInf : W ⊓ plane a v = line a := by
    apply le_antisymm
    · intro x hx
      have hxW : x ∈ W := hx.1
      apply mem_line.mpr
      rcases mem_plane.mp hx.2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hvW hxW).elim
      · have hs := W.add_mem haW hxW
        rw [← add_assoc, BinaryBLRRows.add_self, zero_add] at hs
        exact (hvW hs).elim
    · exact le_inf hLineW (line_le_plane_left _ _)
  obtain ⟨w, hw⟩ := exists_outside_plane hI a v
  have hWeak := weak_mass_actual dim Ω Z hΩ φ hPres hb h hAngle hErg hd hh hbc ha hv hw
    hSmall l hl hMean
  obtain ⟨t, ht, hT⟩ := projected_coefficients dim Ω Z hΩ φ hPres W (row[φ,hPres,hb,h] a v)
  have hL₂ : expectation U[φ] (P (line a)) (sv (row[φ,hPres,hb,h] a v)) =
      dense dim Ω (ofCoefficients dim Z l hl) := by
    rw [← coe_mean dim Ω Z hΩ φ, hMean]
    rfl
  have hT₂ : expectation U[φ] (P W) (sv (row[φ,hPres,hb,h] a v)) =
      dense dim Ω (ofCoefficients dim Z t ht) := by
    rw [← coe_mean dim Ω Z hΩ φ, hT]
    rfl
  have hA := hAngle W (plane a v) hRank (finrank_plane_le _ _)
  rw [hInf] at hA
  have hFixed (D : Span) (hD : line a ≤ D) : sv (f[φ,hPres,hb,h] a) ∈ fixed U[φ] (P D) :=
    signVector_fixed dim Ω Z φ hPres (f[φ,hPres,hb,h] a) D
      (fun g hg => orbit_fixed dim Ω Z φ hPres hb h hh a g (spanStabilizer_anti hD hg))
  have hEst := prediction_angle dim Ω Z (fixed U[φ] (P W)) (fixed U[φ] (P (plane a v)))
    (fixed U[φ] (P (line a))) hA (row[φ,hPres,hb,h] a v) (f[φ,hPres,hb,h] a)
    (signVector_fixed dim Ω Z φ hPres _ _ (pred_fixed dim Ω Z φ hPres hb h hh a v))
    (hFixed _ (line_le_plane_left _ _)) (hFixed W hLineW) (hFixed _ le_rfl)
  change ‖expectation U[φ] (P W) (sv (row[φ,hPres,hb,h] a v)) -
    expectation U[φ] (P (line a)) (sv (row[φ,hPres,hb,h] a v))‖ ≤ _ at hEst
  rw [hT₂, hL₂, pred_disagreement dim Ω Z φ hPres hb h hh ha hv hbc] at hEst
  have hEst' := hEst
  rw [norm_sub_rev] at hEst'
  have hM := margin_event_mass_le dim Ω Z hΩ l t hl ht (hamming_nonneg dim Ω Z _ _) hEst'
  have hInvL (g : elementary I A) (hg : g ∈ P W) :
      exactAction dim (Ω : Filter ℕ) φ g (q dim Ω (ofCoefficients dim Z l hl)) =
        q dim Ω (ofCoefficients dim Z l hl) := by
    rw [← hMean]
    exact TracialConditionalExpectation.expectation_invariant dim Ω hΩ
      (φ.comp (P (line a)).subtype) (el (row[φ,hPres,hb,h] a v))
      ⟨g, spanStabilizer_anti hLineW hg⟩
  have hInvT (g : elementary I A) (hg : g ∈ P W) :
      exactAction dim (Ω : Filter ℕ) φ g (q dim Ω (ofCoefficients dim Z t ht)) =
        q dim Ω (ofCoefficients dim Z t ht) := by
    rw [← hT]
    exact TracialConditionalExpectation.expectation_invariant dim Ω hΩ
      (φ.comp (P W).subtype) (el (row[φ,hPres,hb,h] a v)) ⟨g, hg⟩
  exact ⟨⟨row[φ,hPres,hb,h] a v, l, t, ht, hT,
    fun g hg => canonical_fixed dim Ω Z hΩ φ hPres g l hl (hInvL g hg),
    fun g hg => good_event_fixed dim Ω Z hΩ φ hPres g l t hl ht (hInvL g hg) (hInvT g hg),
    hWeak, hM⟩, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
-- Promote the actual Hilbert-projection covariance to the bounded quotient.
theorem line_mean_covariant (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (M : M₂) (a v : V) :
    exactAction dim (Ω : Filter ℕ) φ (k M)
      (mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v))) =
      mean[hΩ,φ] (line (linearOfUnit M a)) (el (row[φ,hPres,hb,h] (linearOfUnit M a)
        (linearOfUnit M v))) := by
  have hCov : C[φ,hPres] (k M) (row[φ,hPres,hb,h] a v) =
    row[φ,hPres,hb,h] (linearOfUnit M a) (linearOfUnit M v) := by
    unfold pred
    rw [conj_mul_sign, orbit_covariant dim Ω Z φ hPres hb h hh M v,
      orbit_covariant dim Ω Z φ hPres hb h hh M (v + a), map_add]
  apply TracialConditionalExpectation.coeL2_injective dim Ω
  have hAct :
      U[φ] (k M) (coeL2 dim Ω (mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)))) =
        coeL2 dim Ω
          (exactAction dim (Ω : Filter ℕ) φ (k M)
            (mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)))) :=
    action_coe dim Ω φ (k M) (mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)))
  rw [← hAct]
  have hSC : U[φ] (k M) (sv (row[φ,hPres,hb,h] a v)) =
    sv (C[φ,hPres] (k M) (row[φ,hPres,hb,h] a v)) :=
    signVector_conj dim Ω Z φ (k M) (row[φ,hPres,hb,h] a v) hPres
  have hStab : P (line (linearOfUnit M a)) = (P (line a)).map (MulAut.conj (k M)).toMonoidHom :=
    line_stabilizer_covariance M a
  rw [coe_mean, coe_mean, expectation_covariance, ← hStab, hSC, hCov]

set_option maxHeartbeats 1250000 in
-- Each row[φ,hPres,hb,h] spectral sign agrees with the equivariant corrected column.
theorem corrected_row_is_orbit (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) {v₀ : V}
    (hv₀ : v₀ ∉ line base)
    (m : ∀ i, J i → ℝ) (hm : ∀ i j, |m i j| ≤ 1)
    (hMean : mean[hΩ,φ] (line base) (el (row[φ,hPres,hb,h] base v₀)) =
      q dim Ω (ofCoefficients dim Z m hm))
    (hFixed : Fixed dim Ω Z φ base (canonicalSign dim Ω Z hΩ m))
    {a v : V} (ha : a ≠ 0) (hv : v ∉ line a)
    (l : ∀ i, J i → ℝ) (hl : ∀ i j, |l i j| ≤ 1)
    (hL : mean[hΩ,φ] (line a) (el (row[φ,hPres,hb,h] a v)) =
      q dim Ω (ofCoefficients dim Z l hl)) :
    canonicalSign dim Ω Z hΩ l =
      orbit dim Ω Z φ hPres hb (canonicalSign dim Ω Z hΩ m) a := by
  let M := columnMatrix hb a ha
  have hMa : linearOfUnit M base = a := columnMatrix_spec hb a ha
  have hv' : linearOfUnit M v₀ ∉ line a := by
    intro hV
    apply hv₀
    rcases mem_line.mp hV with h | h
    · apply mem_line.mpr
      exact Or.inl ((linearOfUnit M).injective (by rw [h, map_zero]))
    · apply mem_line.mpr
      exact Or.inr ((linearOfUnit M).injective (h.trans hMa.symm))
  have hTransport := line_mean_covariant dim Ω Z hΩ φ hPres hb h hh M base v₀
  rw [hMa, hMean, common_line_mean dim Ω Z hΩ φ hPres hb h hh ha hv' hv, hL] at hTransport
  rw [orbit_of_transport dim Ω Z φ hPres hb _ hFixed M hMa]
  exact (Subtype.ext (canonical_conjugate dim Ω Z hΩ φ hPres (k M) m l hm hl hTransport)).symm

set_option maxHeartbeats 900000 in
-- Tie the output spectral sign to this particular coefficient representative.
include hPres in
theorem chosen_majority_near
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (D : Span) (x y : S)
    (hy : ∀ g ∈ P D, φ g * y.val * (φ g)⁻¹ = y.val)
    (l : ∀ i, J i → ℝ) (hl : ∀ i j, |l i j| ≤ 1)
    (hMean : mean[hΩ,φ] D (el x) = q dim Ω (ofCoefficients dim Z l hl))
    (hR : ∀ g ∈ P D, φ g * (canonicalSign dim Ω Z hΩ l).val * (φ g)⁻¹ =
      (canonicalSign dim Ω Z hΩ l).val) :
    hdist (canonicalSign dim Ω Z hΩ l) y ≤ 2 * hdist x y := by
  let r := canonicalSign dim Ω Z hΩ l
  have hPair (z : S) (hz : ∀ g ∈ P D, φ g * z.val * (φ g)⁻¹ = z.val) :
      mass dim Ω (el z * q dim Ω (ofCoefficients dim Z l hl)) = mass dim Ω (el z * el x) := by
    have hInv (g : P D) : exactAction dim (Ω : Filter ℕ) (φ.comp (P D).subtype) g (el z) =
        el z := by
      change exactAction dim (Ω : Filter ℕ) φ g.val (el z) = el z
      rw [signElement_conj dim Ω Z φ g.val z hPres]
      exact congrArg el (Subtype.ext (hz g.val g.property))
    have he := TracialConditionalExpectation.expectation_pairing dim Ω hΩ
      (φ.comp (P D).subtype) (el x) (el z) hInv
    have hMean' : TracialConditionalExpectation.expectation dim Ω hΩ
        (φ.comp (P D).subtype) (el x) = q dim Ω (ofCoefficients dim Z l hl) := hMean
    rw [signElement_star, hMean'] at he
    exact congrArg Complex.re he
  have hOpt := sign_objective dim Ω Z hΩ hd l hl y
  change mass dim Ω (el y * q dim Ω (ofCoefficients dim Z l hl)) ≤
    mass dim Ω (el r * q dim Ω (ofCoefficients dim Z l hl)) at hOpt
  rw [hPair y hy, hPair r hR] at hOpt
  have hD : hdist r x ≤ hdist y x := by
    unfold hamming
    rw [signElement_mul, signElement_mul, negative_mass dim Ω hd, negative_mass dim Ω hd]
    linarith
  rw [hamming_comm dim Ω Z y x] at hD
  exact (hamming_triangle dim Ω Z hd r x y).trans (by linarith only [hD])

set_option maxHeartbeats 2000000 in
-- Assemble the three actual parity rows over the same binary output plane.
theorem invariant_step (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    {base : V} (hb : base ≠ 0) (h : S) (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed U[φ] ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (hI : 3 ≤ Fintype.card I)
    (hh : Fixed dim Ω Z φ base h) (b : V)
    (hAB : LinearIndependent (ZMod 2) ![base, b]) (hb₀ : b ≠ 0)
    (hAB₀ : base + b ≠ 0) (hSmall : defect'[φ,hPres,hb,h] base b ≤ 1 / 100) :
    ∃ r : S, Fixed dim Ω Z φ base r ∧
      hdist h r ≤ 2 * defect'[φ,hPres,hb,h] base b ∧
      defect dim Ω Z φ hPres hb r base b ≤
        3600 * (1 / 10000 : ℝ) ^ 2 * defect'[φ,hPres,hb,h] base b := by
  let W := plane base b
  obtain ⟨v, hv⟩ := exists_outside_plane hI base b
  have hBase : base ∈ W := mem_plane.mpr (Or.inr (Or.inl rfl))
  have hB : b ∈ W := mem_plane.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hABW : base + b ∈ W := W.add_mem hBase hB
  have hv' : base + v ∉ W := by
    intro hw
    apply hv
    have hs := W.add_mem hBase hw
    rwa [← add_assoc, BinaryBLRRows.add_self, zero_add] at hs
  have hL₁ : v ∉ line base := fun he => hv (line_le_of_mem hBase he)
  have hL₂ : base + v ∉ line b := fun he => hv' (line_le_of_mem hB he)
  have hL₃ : v ∉ line (base + b) := fun he => hv (line_le_of_mem hABW he)
  obtain ⟨l₁, hl₁, hL₁Eq, hrFix⟩ := invariant_conditional_majority dim Ω Z hΩ φ hPres
    (P (line base)) (row[φ,hPres,hb,h] base v)
  let r := canonicalSign dim Ω Z hΩ l₁
  obtain ⟨l₂, hl₂, hL₂Eq⟩ := projected_coefficients dim Ω Z hΩ φ hPres
    (line b) (row[φ,hPres,hb,h] b (base + v))
  obtain ⟨l₃, hl₃, hL₃Eq⟩ := projected_coefficients dim Ω Z hΩ φ hPres
    (line (base + b)) (row[φ,hPres,hb,h] (base + b) v)
  have hRank : Module.finrank (ZMod 2) W ≤ 2 := finrank_plane_le _ _
  obtain ⟨d₁, hD₁, hC₁⟩ := row_piece dim Ω Z hΩ φ hPres hb h hAngle hErg hd hh hAB hb
    hBase hv hRank hI hSmall l₁ hl₁ hL₁Eq.symm
  obtain ⟨d₂, hD₂, hC₂⟩ := row_piece dim Ω Z hΩ φ hPres hb h hAngle hErg hd hh
    hAB hb₀ hB hv' hRank hI hSmall l₂ hl₂ hL₂Eq
  obtain ⟨d₃, hD₃, hC₃⟩ := row_piece dim Ω Z hΩ φ hPres hb h hAngle hErg hd hh
    hAB hAB₀ hABW hv hRank hI hSmall l₃ hl₃ hL₃Eq
  have hRaw : d₁.pred * d₂.pred * d₃.pred = 1 := by
    rw [hD₁, hD₂, hD₃, parity_product]
  have hC₂' := corrected_row_is_orbit dim Ω Z hΩ φ hPres hb h hh hL₁ l₁ hl₁ hL₁Eq.symm
    hrFix hb₀ hL₂ l₂ hl₂ hL₂Eq
  have hC₃' := corrected_row_is_orbit dim Ω Z hΩ φ hPres hb h hh hL₁ l₁ hl₁ hL₁Eq.symm
    hrFix hAB₀ hL₃ l₃ hl₃ hL₃Eq
  have hK := TracialInvariantMajorityStep.contraction_from_piece_data
    dim Ω Z hΩ φ (P W) d₁ d₂ d₃ hRaw
  unfold TracialInvariantMajorityStep.corrected at hK
  rw [hC₁, hC₂, hC₃, hC₂', hC₃'] at hK
  refine ⟨r, hrFix, ?_, ?_⟩
  · have hD := chosen_majority_near dim Ω Z hΩ φ hPres hd _ (row[φ,hPres,hb,h] base v)
      (f[φ,hPres,hb,h] base)
      (orbit_fixed dim Ω Z φ hPres hb h hh base) l₁ hl₁ hL₁Eq.symm hrFix
    have hDEq := pred_disagreement dim Ω Z φ hPres hb h hh hb hL₁ hAB
    rw [hDEq, orbit_base dim Ω Z φ hPres hb h hh] at hD
    exact (hamming_comm dim Ω Z h r).trans_le hD
  · unfold defect
    rwa [orbit_base dim Ω Z φ hPres hb r hrFix]

end Papers.LowTotalDegree.BCSHalting.TracialBinaryRows
