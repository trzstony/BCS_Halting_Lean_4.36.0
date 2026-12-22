module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRArbitraryCode
public import Papers.LowTotalDegree.BCSHalting.TracialBLRCodeSeparation
public import Papers.LowTotalDegree.BCSHalting.SmallComplementSpanAngle
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
import Mathlib.Tactic

/-! The simultaneous correction and separation theorem of §7 for the exact
commutative tracial quotient on which the halting construction applies it.
The free-algebra angle and the generator bound are discharged internally. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBLRCorrectionSeparation

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterHamming TracialHilbertAction
open TracialBinaryOrbit TracialBinaryRows TracialBLRInvariantCode TracialBLRArbitraryCode
open TracialBLRCodeSeparation TracialPOneSignRounding TracialInvariantSignCorrection
open EJPOneProjection EJPrecisionBounds MatrixSOSKazhdanInputs HilbertSubgroupProjection
open TracialCenterCodeSeparation TracialMajorityWeakMass SmallComplementSpanAngle

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "S" => Signs dim Ω Z

/-- The manuscript's first coordinate vector. -/
def first (n : ℕ) : Fin (n + 4) → ZMod 2 := Pi.single 0 1

/-- The manuscript's second coordinate vector. -/
def second (n : ℕ) : Fin (n + 4) → ZMod 2 := Pi.single 1 1

theorem first_ne_zero (n : ℕ) : first n ≠ 0 := by
  intro h
  simpa only [first, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using congrFun h 0

theorem second_ne_zero (n : ℕ) : second n ≠ 0 := by
  intro h
  simpa only [second, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using congrFun h 1

theorem first_ne_second (n : ℕ) : first n ≠ second n := by
  intro h
  have h01 : (0 : Fin (n + 4)) ≠ 1 := by
    intro e
    have hv := congrArg Fin.val e
    change 0 = 1 at hv
    omega
  simpa only [first, second, Pi.single_eq_same, Pi.single_eq_of_ne h01, one_ne_zero]
    using congrFun h 0

theorem first_add_second_ne_zero (n : ℕ) : first n + second n ≠ 0 := by
  intro h
  have h01 : (0 : Fin (n + 4)) ≠ 1 := by
    intro e
    have hv := congrArg Fin.val e
    change 0 = 1 at hv
    omega
  simpa only [Pi.add_apply, Pi.zero_apply, first, second, Pi.single_eq_same,
    Pi.single_eq_of_ne h01, add_zero, one_ne_zero] using congrFun h 0

theorem first_second_independent (n : ℕ) :
    LinearIndependent (ZMod 2) ![first n, second n] :=
  BinaryFrameTransitivity.independent_pair_of_distinct (first_ne_zero n) (second_ne_zero n)
    (first_ne_second n)

variable (n : ℕ) (φ : CoordGroup n →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns (G := CoordGroup n) dim Ω Z φ)

local notation "d" => hamming dim Ω Z

/-- The literal finite generator maximum of §7. -/
def eta (a : S) : ℝ :=
  sSup (Set.range fun s : POneLetter (n + 1) => d a
    (conjugateSign dim Ω Z φ hPres (columnGenerator n s).val a))

/-- The BLR defect on the manuscript's first two coordinate vectors. -/
def rho (a : S) : ℝ :=
  defect dim Ω Z φ hPres (first_ne_zero n) a (first n) (second n)

/-- Codewords are exactly the invariant signs whose transported extension is
multiplicative on every pair of binary vectors. -/
def IsCodeword (a : S) : Prop :=
  Fixed dim Ω Z φ (first n) a ∧
    ∀ v w, orbit dim Ω Z φ hPres (first_ne_zero n) a v *
      orbit dim Ω Z φ hPres (first_ne_zero n) a w =
      orbit dim Ω Z φ hPres (first_ne_zero n) a (v + w)

/-- An explicit rank-only correction constant for the quotient theorem. -/
def correctionConstant (n : ℕ) : ℝ := 100 + 1204 * (pOneFactor n : ℝ) ^ 2

/-- The maximum is realized by a literal generator, rather than just an upper bound. -/
theorem eta_attained (a : S) :
    ∃ s : POneLetter (n + 1), eta dim Ω Z n φ hPres a =
      d a (conjugateSign dim Ω Z φ hPres (columnGenerator n s).val a) := by
  let f := fun s : POneLetter (n + 1) => d a (conjugateSign dim Ω Z φ hPres
    (columnGenerator n s).val a)
  obtain ⟨_, hmax⟩ := (Set.finite_range f).isCompact.exists_isGreatest (Set.range_nonempty _)
  obtain ⟨s, rfl⟩ := hmax.1
  exact ⟨s, hmax.csSup_eq⟩

private theorem generator_le_eta (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (a : S)
    (s : POneLetter (n + 1)) :
    d (conjugateSign dim Ω Z φ hPres (columnGenerator n s).val a) a ≤
      eta dim Ω Z n φ hPres a := by
  rw [hamming_comm dim Ω Z]
  apply le_csSup _ (Set.mem_range_self s)
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact event_mass_le_one dim Ω hd (negative_sign_event dim Ω Z _)

private theorem fixed_of_eta_zero (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (a : S) (h : eta dim Ω Z n φ hPres a = 0) : Fixed dim Ω Z φ (first n) a := by
  let _ := TracialCenterHammingMetric.hammingMetric dim Ω Z hd
  have hG (s : POneLetter (n + 1)) :
      conjugateSign dim Ω Z φ hPres (columnGenerator n s).val a = a := by
    apply eq_of_dist_eq_zero
    change d (conjugateSign dim Ω Z φ hPres (columnGenerator n s).val a) a = 0
    exact le_antisymm ((generator_le_eta dim Ω Z n φ hPres hd a s).trans h.le)
      (hamming_nonneg dim Ω Z _ _)
  intro g hg
  change g ∈ BinarySpanAngle.spanStabilizer (A := MatrixMachineWitness.A)
    (BinaryBLRRows.line (first n)) at hg
  rw [first, BinaryCoordinateStabilizer.line_fixColumn] at hg
  have hVec (k : CoordGroup n) :
      tracialIso dim Ω φ k (signVector dim Ω Z a) =
        signVector dim Ω Z (conjugateSign dim Ω Z φ hPres k a) :=
    signVector_conj dim Ω Z φ k a hPres
  have hDist := column_displacement n (tracialIso dim Ω φ) (signVector dim Ω Z a) 0
    (by norm_num) (fun s => by
      rw [hVec, hG s, sub_self, norm_zero]) ⟨g, hg⟩
  change ‖tracialIso dim Ω φ g (signVector dim Ω Z a) - signVector dim Ω Z a‖ ≤
    (pOneFactor n : ℝ) * 0 at hDist
  rw [mul_zero, hVec] at hDist
  have hv := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hDist (norm_nonneg _)))
  have hSign : conjugateSign dim Ω Z φ hPres g a = a := by
    apply eq_of_dist_eq_zero
    change d (conjugateSign dim Ω Z φ hPres g a) a = 0
    rw [TracialCenterHammingMetric.hamming_eq_sq, hv, sub_self, norm_zero]
    norm_num
  exact congrArg Subtype.val hSign

set_option maxHeartbeats 2200000 in
-- Elaborate the correction, invariant iteration and separation at the same coordinate pair.
/-- All conclusions of §7 are simultaneous on the actual quotient code.
There is no supplied analytic angle hypothesis, no supplied correction
operation, and neither side of the distance separation is lost. -/
theorem correction_and_separation (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) :
    (∀ a b : S, IsCodeword dim Ω Z n φ hPres a → IsCodeword dim Ω Z n φ hPres b → a ≠ b →
      1 / 2 - 1 / 10000 ≤ d a b ∧ d a b ≤ 1 / 2 + 1 / 10000) ∧
    (∀ a : S, ∃ b : S, IsCodeword dim Ω Z n φ hPres b ∧
      d a b ≤ correctionConstant n * (eta dim Ω Z n φ hPres a + rho dim Ω Z n φ hPres a)) ∧
    (∀ a : S, eta dim Ω Z n φ hPres a = 0 → rho dim Ω Z n φ hPres a ≤ 1 / 100 →
      ∃ b : S, IsCodeword dim Ω Z n φ hPres b ∧ d a b ≤ 3 * rho dim Ω Z n φ hPres a) := by
  have hAngle := free_tracial_angle dim Ω φ (by simpa only [Fintype.card_fin] using hr)
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb hne
    have hh := separated_codewords dim Ω Z φ hPres hAngle hErg hd (first_ne_zero n)
      a b ha.1 hb.1 hne (second_ne_zero n) (first_ne_second n) (first_add_second_ne_zero n)
      (ha.2 _ _) (hb.2 _ _)
    obtain ⟨hl, hu⟩ := abs_le.mp hh
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  · intro a
    obtain ⟨s, hs⟩ := eta_attained dim Ω Z n φ hPres a
    have hη : 0 ≤ eta dim Ω Z n φ hPres a := by
      rw [hs]
      exact hamming_nonneg dim Ω Z _ _
    have hρ : 0 ≤ rho dim Ω Z n φ hPres a := hamming_nonneg dim Ω Z _ _
    obtain ⟨b, hb, hnear, hadd⟩ := correction_actual dim Ω Z hΩ n φ hPres hAngle hErg hd
      (first_ne_zero n) (second n) (first_second_independent n) (second_ne_zero n)
      (first_add_second_ne_zero n) a (generator_le_eta dim Ω Z n φ hPres hd a) hη
    refine ⟨b, ⟨hb, hadd⟩, hnear.trans ?_⟩
    change 100 * rho dim Ω Z n φ hPres a + _ ≤ _
    unfold correctionConstant
    nlinarith only [hη, hρ, mul_nonneg (sq_nonneg (pOneFactor n : ℝ)) hρ]
  · intro a hη hρ
    have hdim : 3 ≤ Fintype.card (Fin (n + 4)) := by simp only [Fintype.card_fin]; omega
    obtain ⟨b, hb, hNear, _, hadd⟩ := correction_of_small_invariant_defect dim Ω Z hΩ φ hPres
      hAngle hErg hd hdim (first_ne_zero n) a (fixed_of_eta_zero dim Ω Z n φ hPres hd a hη)
      (second n) (first_second_independent n) (second_ne_zero n) (first_add_second_ne_zero n) hρ
    exact ⟨b, ⟨hb, hadd⟩, hNear⟩

end Papers.LowTotalDegree.BCSHalting.TracialBLRCorrectionSeparation
