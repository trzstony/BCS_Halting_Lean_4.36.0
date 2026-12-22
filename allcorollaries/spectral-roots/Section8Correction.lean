import Section8CorrectionReuse
import Section8CodeIdentification
import Section8TracialSeparation

/-! Section 8, Step 8: separated exact code and linear correction from
the actual coefficient-root tests. The span-angle hypothesis is supplied
by the already checked uniform actual-root projection theorem. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8Correction

open Filter RootSystem AbstractBinarySpanAngle AbstractColumnStabilizer
open Papers.LowTotalDegree.BCSHalting
open BinaryAdaptedCoordinates BinarySpanTransport BinaryBLRRows BinaryFrameTransitivity
open TracialUnitaryQuotient CenterSignRounding TracialCenterInvariantL2
open TracialHilbertAction HilbertSubgroupProjection TracialInvariantSignCorrection
open TracialCenterHamming TracialCenterHammingMetric TracialCenterSignModule
open Section8TracialOrbit Section8TracialRows Section8TracialSeparation

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [CharP A 2] [Algebra (ZMod 2) A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "V" => Columns (I := I)
local notation "S" => Signs dim Ω Z
local notation "d" => hamming dim Ω Z
local notation "P" => spanStabilizer B
local notation "C" => conjugateSign dim Ω Z φ hPres
local notation "f" => Section8TracialOrbit.orbit B dim Ω Z φ hPres
local notation "δ" => Section8TracialOrbit.defect B dim Ω Z φ hPres
local notation "u" => tracialIso dim Ω φ

def Code {base : V} (hb : base ≠ 0) (a : S) : Prop :=
  Fixed B dim Ω Z φ base a ∧ ∀ v w, f hb a v * f hb a w = f hb a (v + w)

omit [CharP A 2] [Algebra (ZMod 2) A] in
theorem code_iff_reference (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    {base b : V} (hb : base ≠ 0) (hAB : LinearIndependent (ZMod 2) ![base,b]) (a : S) :
    Code B dim Ω Z φ hPres hb a ↔ Fixed B dim Ω Z φ base a ∧ δ hb a base b = 0 := by
  let _ := hammingMetric dim Ω Z hd
  constructor
  · rintro ⟨hf,ha⟩
    refine ⟨hf,?_⟩
    exact (dist_eq_zero.mpr (ha base b))
  · rintro ⟨hf,ha⟩
    refine ⟨hf,?_⟩
    have hh : f hb a base * f hb a b = f hb a (base+b) := eq_of_dist_eq_zero ha
    let ρ := signAction dim (Ω : Filter ℕ) Z φ hPres
    have hFix := (fixedAt_iff B dim Ω Z φ hPres _ _).2 hf
    have hRef : Section8OrbitTransport.orbit B ρ (transports hb) (Additive.ofMul a) (base+b) =
        Section8OrbitTransport.orbit B ρ (transports hb) (Additive.ofMul a) base +
          Section8OrbitTransport.orbit B ρ (transports hb) (Additive.ofMul a) b := hh.symm
    intro v w
    exact (congrArg Additive.toMul (Section8CodeIdentification.additive_of_reference B ρ
      (transports hb) hb _ hFix hAB hRef v w)).symm

omit [Algebra (ZMod 2) A] in
theorem rank_angle (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I) : Angle B dim Ω φ :=
  fun X Y hX hY => arbitrary_projection_angle_complex B u X Y hr hX hY

omit [Fintype I] in
theorem basis_ne_zero (i : I) : (Pi.single i (1 : ZMod 2) : V) ≠ 0 := by
  intro h
  have he := congrFun h i
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at he

omit [Algebra (ZMod 2) A] in
theorem separated (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : centerSpace dim Ω Z ⊓ fixed u ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    {base b : V} (hb : base ≠ 0) (hB : b ≠ 0) (hDistinct : base ≠ b) (hSum : base+b ≠ 0)
    {x y : S} (hx : Code B dim Ω Z φ hPres hb x) (hy : Code B dim Ω Z φ hPres hb y) (hne : x ≠ y) :
    1 / 2 - 1 / 10000 ≤ d x y ∧ d x y ≤ 1 / 2 + 1 / 10000 := by
  have h := separated_codewords B dim Ω Z φ hPres (rank_angle B dim Ω φ hr)
    hErg hd hb x y hx.1 hy.1 hne hB hDistinct hSum (hx.2 _ _) (hy.2 _ _)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

set_option maxHeartbeats 2500000 in
theorem corrected (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : centerSpace dim Ω Z ⊓ fixed u ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (i : I) {b : V} (hB : b ≠ 0) (hSum : Pi.single i 1 + b ≠ 0)
    (hAB : LinearIndependent (ZMod 2) ![(Pi.single i 1 : V),b])
    (E : Submodule (ZMod 2) A)
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (a : S) (η : ℝ) (hη : 0 ≤ η)
    (hTest : ∀ j k : I, ∀ hjk : j ≠ k, k ≠ i → ∀ s ∈ E,
      d (C (root j k hjk s) a) a ≤ η) :
    ∃ y : S, Code B dim Ω Z φ hPres (basis_ne_zero i) y ∧
      d a y ≤ 100 * δ (basis_ne_zero i) a (Pi.single i 1) b +
        1204 * Section8CorrectionReuse.columnConstant ({i} : Set I) ^ 2 * η := by
  let base : V := Pi.single i 1
  let hb : base ≠ 0 := basis_ne_zero i
  let D : Set I := {i}
  let P₁ : Subgroup G := outside (A := A) D
  have hSub : P (line base) = P₁ := Section8CodeIdentification.actual_line_basis_stabilizer B i
  let T := transports hb
  let k (v : V) : G := B.hom (T.mat v)
  let pd := pairDefect dim Ω Z φ hPres (k base) (k b) (k (base+b))
  have hPd (x : S) : pd x = δ hb x base b := by
    unfold pd pairDefect Section8TracialOrbit.defect
    rw [orbit_eq_of_nonzero B dim Ω Z φ hPres hb x hb,
      orbit_eq_of_nonzero B dim Ω Z φ hPres hb x hB,
      orbit_eq_of_nonzero B dim Ω Z φ hPres hb x hSum]
  have hFixed (x : S) : (x ∈ invariantSigns dim Ω Z φ hPres P₁) ↔ Fixed B dim Ω Z φ base x := by
    unfold Fixed
    rw [hSub]
    change (∀ g ∈ P₁, C g x = x) ↔ _
    exact ⟨fun hx g hg => congrArg Subtype.val (hx g hg), fun hx g hg => Subtype.ext (hx g hg)⟩
  have hStep : ∀ x ∈ invariantSigns dim Ω Z φ hPres P₁, pd x ≤ 1 / 100 →
      ∃ y ∈ invariantSigns dim Ω Z φ hPres P₁, d x y ≤ 2 * pd x ∧
        pd y ≤ SignCorrectionIteration.rate * pd x := by
    intro x hx hs
    rw [hPd] at hs
    obtain ⟨y,hy,hn,hc⟩ := invariant_step B dim Ω Z hΩ φ hPres hb x
      (rank_angle B dim Ω φ hr) hErg hd (by omega) ((hFixed x).1 hx) b hAB hB hSum hs
    exact ⟨y, (hFixed y).2 hy, by rwa [hPd],
      by simpa only [hPd, SignCorrectionIteration.rate] using hc⟩
  classical
  have hq : 3 ≤ Fintype.card {j // j ∉ D} := by
    rw [Fintype.card_subtype_compl]
    have hs : Fintype.card D = 1 := by
      let e : D ≃ Unit := by
        refine ⟨fun _ => (), fun _ => ⟨i,rfl⟩, ?_, ?_⟩
        · intro j
          exact Subtype.ext (Set.mem_singleton_iff.mp j.property).symm
        · intro j
          cases j
          rfl
      rw [Fintype.card_congr e, Fintype.card_unique]
    change Fintype.card I - Fintype.card D ≥ 3
    omega
  let F₀ : Fintype {j // j ∉ D} := inferInstance
  have hq₀ : 3 ≤ @Fintype.card _ F₀ := hq
  have hqq (F : Fintype {j // j ∉ D}) : 3 ≤ @Fintype.card _ F :=
    (Subsingleton.elim F₀ F) ▸ hq₀
  obtain ⟨y, hy, hz, hn⟩ := Section8CorrectionReuse.arbitrary_sign_from_invariant_step
    dim Ω Z φ hPres hΩ hd D E (hqq _) hOne hGen (k base) (k b) (k (base+b)) hStep
      a η hη (fun j k hjk hki s hs => hTest j k hjk (by simpa [D] using hki) s hs)
  change pd y = 0 at hz
  change d a y ≤ 100 * pd a + _ at hn
  rw [hPd] at hz hn
  exact ⟨y, (code_iff_reference B dim Ω Z φ hPres hd hb hAB y).2 ⟨(hFixed y).1 hy,hz⟩, hn⟩

/-- The literal supremum of the selected coefficient root tests.
The zero in the range makes this definition valid even at rank zero. -/
def eta (i : I) (E : Submodule (ZMod 2) A) (a : S) : ℝ :=
  sSup (insert 0 {t | ∃ (j k : I) (hjk : j ≠ k) (_ : k ≠ i) (s : A) (_ : s ∈ E),
    t = d a (C (root j k hjk s) a)})

omit [Fintype I] [DecidableEq I] [CharP A 2] in
theorem eta_nonneg_and_test (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (i : I) (E : Submodule (ZMod 2) A) (a : S) :
    0 ≤ eta dim Ω Z φ hPres i E a ∧
    ∀ j k : I, ∀ hjk : j ≠ k, k ≠ i → ∀ s ∈ E,
      d (C (root j k hjk s) a) a ≤ eta dim Ω Z φ hPres i E a := by
  unfold eta
  have hUpper : BddAbove (insert (0 : ℝ) {t | ∃ (j k : I) (hjk : j ≠ k)
       (_ : k ≠ i) (s : A) (_ : s ∈ E), t = d a (C (root j k hjk s) a)}) := by
    refine ⟨1,?_⟩
    rintro t (rfl | ⟨j,k,hjk,hki,s,hs,rfl⟩)
    · norm_num
    · exact TracialMajorityWeakMass.event_mass_le_one dim Ω hd
        (TracialCenterCodeSeparation.negative_sign_event dim Ω Z _)
  refine ⟨le_csSup hUpper (Set.mem_insert _ _),?_⟩
  intro j k hjk hki s hs
  rw [hamming_comm dim Ω Z]
  exact le_csSup hUpper (Set.mem_insert_of_mem _ ⟨j,k,hjk,hki,s,hs,rfl⟩)

set_option maxHeartbeats 2000000 in
theorem correct_to_code (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : centerSpace dim Ω Z ⊓ fixed u ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (i : I) {b : V} (hB : b ≠ 0) (hSum : Pi.single i 1 + b ≠ 0)
    (hAB : LinearIndependent (ZMod 2) ![(Pi.single i 1 : V),b])
    (E : Submodule (ZMod 2) A)
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (a : S) :
    ∃ y : S, Code B dim Ω Z φ hPres (basis_ne_zero i) y ∧
      d a y ≤ (100 + 1204 * Section8CorrectionReuse.columnConstant ({i} : Set I) ^ 2) *
        (eta dim Ω Z φ hPres i E a + δ (basis_ne_zero i) a (Pi.single i 1) b) := by
  obtain ⟨hη, hTests⟩ := eta_nonneg_and_test dim Ω Z φ hPres hd i E a
  obtain ⟨y,hy,hn⟩ := corrected B dim Ω Z φ hPres hΩ hr hErg hd i hB hSum hAB E hOne hGen
    a (eta dim Ω Z φ hPres i E a) hη hTests
  refine ⟨y,hy,hn.trans ?_⟩
  have hδ : 0 ≤ δ (basis_ne_zero i) a (Pi.single i 1) b := hamming_nonneg dim Ω Z _ _
  nlinarith only [hη, mul_nonneg (sq_nonneg (Section8CorrectionReuse.columnConstant
    ({i} : Set I))) hδ]

end HaltingLCS.SpectralRoots.Section8Correction
