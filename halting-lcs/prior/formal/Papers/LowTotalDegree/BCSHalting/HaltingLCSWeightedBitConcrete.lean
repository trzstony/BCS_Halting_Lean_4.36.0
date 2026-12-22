module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitSoundness
public import Papers.LowTotalDegree.BCSHalting.CVYBitResources
import Mathlib.Tactic

/-! Instantiate the weighted game at the exact minimum power of two in
Halting-LCS, and verify its finite cardinality and answer-space bounds.
These are not an executable sampler or a polynomial-time emission proof. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted

open Matrix Cslib.Quantum StrategyMatrix
open CVYBase (maxDensity)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

def manuscriptFactor (k : ℕ) : ℕ :=
  8 * (bitOuterDim k + bitInnerDim k + 1) * (bitOuterTestDegree k + 1)

abbrev ManuscriptField (k : ℕ) := BitField (manuscriptFactor k) k

theorem manuscript_target (k : ℕ) :
    bitFieldTarget (manuscriptFactor k) k =
      max (bitGridSide k)
        (8 * (bitOuterDim k + bitInnerDim k + 1) * (bitOuterTestDegree k + 1) ^ 2) := by
  have hf : 4 ≤ manuscriptFactor k := by
    unfold manuscriptFactor
    calc
      4 ≤ 8 := by omega
      _ = 8 * 1 * 1 := by simp
      _ ≤ _ := by gcongr <;> omega
  rw [bitFieldTarget, max_eq_right (Nat.mul_le_mul_right _ hf), manuscriptFactor, pow_two,
    Nat.mul_assoc]

theorem outerDim_le_testDegree (k : ℕ) : bitOuterDim k ≤ bitOuterTestDegree k := by
  have hgrid := bitGridSide_ge_four k
  calc
    bitOuterDim k = bitOuterDim k * 1 := by simp
    _ ≤ bitOuterDegree k := Nat.mul_le_mul_left _ (by omega)
    _ ≤ bitOuterTestDegree k := degree_le_bitLiftBound _

/-- Comparing with the previously bounded 3200-field exponent suffices:
the exact manuscript field is at most the cube of that field size. -/
theorem manuscriptExponent_le (k : ℕ) :
    bitFieldExponent (manuscriptFactor k) k ≤ 3 * bitFieldExponent 3200 k := by
  let t := bitOuterTestDegree k + 1
  let E := bitFieldExponent 3200 k
  have ht : 3200 * t ≤ 2 ^ E := by
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (bitFieldTarget_le 3200 k))
  have hg : bitGridSide k ≤ 2 ^ E := (le_max_left _ _).trans (bitFieldTarget_le 3200 k)
  have hm := outerDim_le_testDegree k
  have hs := bitInnerDim_le_outerDegree k
  have hp : 8 * (bitOuterDim k + bitInnerDim k + 1) * t ^ 2 ≤ 16 * t ^ 3 := by
    calc
      _ ≤ 8 * (2 * t) * t ^ 2 := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        unfold t
        omega
      _ = _ := by ring
  apply (bitFieldExponent_le_iff ..).mpr
  rw [manuscript_target]
  apply max_le
  · exact hg.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 16 * t ^ 3 := hp
      _ ≤ 3200 ^ 3 * t ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = (3200 * t) ^ 3 := by rw [mul_pow]
      _ ≤ (2 ^ E) ^ 3 := Nat.pow_le_pow_left ht _
      _ = _ := by rw [← pow_mul, mul_comm E]

theorem manuscript_log_products (k : ℕ) :
    bitOuterDim k * bitFieldExponent (manuscriptFactor k) k ≤ 99 * bitGridSide k ∧
      (bitInnerDim k + 1) * bitFieldExponent (manuscriptFactor k) k ≤ 792 * bitGridSide k := by
  obtain ⟨hm, hs⟩ := cvyBit_log_products k
  have he := manuscriptExponent_le k
  constructor
  · calc
      _ ≤ bitOuterDim k * (3 * bitFieldExponent 3200 k) := Nat.mul_le_mul_left _ he
      _ = 3 * (bitOuterDim k * bitFieldExponent 3200 k) := by ring
      _ ≤ 3 * (33 * bitGridSide k) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  · calc
      _ ≤ (bitInnerDim k + 1) * (3 * bitFieldExponent 3200 k) := Nat.mul_le_mul_left _ he
      _ = 3 * ((bitInnerDim k + 1) * bitFieldExponent 3200 k) := by ring
      _ ≤ 3 * (264 * bitGridSide k) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem manuscriptAliceAnswerBits (k : ℕ) :
    Module.finrank Bit (Coefficients (ManuscriptField k) (bitInnerDim k)) ≤
      792 * bitGridSide k := by
  rw [concreteBitAlice_finrank]
  exact (manuscript_log_products k).2

section Concrete

variable (k : ℕ) [Fintype (ManuscriptField k)] [DecidableEq (ManuscriptField k)]
local notation "F₀" => ManuscriptField k
local notation "m₀" => bitOuterDim k
local notation "s₀" => bitInnerDim k
local notation "b₀" => bitOuterTestDegree k

def concreteLocations : Fin k → Point F₀ m₀ :=
  gridPoint (concreteGridNodes (manuscriptFactor k) k) ∘ concreteGridLabels k

/-- Exact weighted finite game at the manuscript's field size. -/
def concreteTestLaw (ξ : PMF (Fin k)) : PMF (BitTest F₀ k m₀ s₀) :=
  testLaw ξ (concreteLocations k) (bitOuterDim_pos k) (bitInnerDim_pos k)

omit [DecidableEq F₀] in
theorem manuscriptField_quadratic :
    8 * (m₀ + s₀ + 1) * (b₀ + 1) ^ 2 ≤ Fintype.card F₀ := by
  rw [← Nat.card_eq_fintype_card, bitField_card]
  have h := bitFieldTarget_le (manuscriptFactor k) k
  rw [manuscript_target] at h
  exact (le_max_right _ _).trans h

/-- The old explicit honest maps win every support test of the new law:
their pointwise acceptance proof never depended on the index law. -/
theorem concrete_perfect (ξ : PMF (Fin k)) (bits : Fin k → Bit)
    {test : BitTest F₀ k m₀ s₀} (ht : test ∈ (concreteTestLaw k ξ).support) :
    bitAccepts (concreteBitFunctional (manuscriptFactor k) k)
      (fun a => concreteBitAlice (manuscriptFactor k) k a bits)
      (fun b => concreteBitBob (manuscriptFactor k) k b bits) bits test := by
  unfold concreteTestLaw testLaw at ht
  obtain ⟨draw, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact gridHonest_accepts_draw (concreteGridNodes (manuscriptFactor k) k).injective
    (concreteGridLabels k).injective (concreteBitFunctional (manuscriptFactor k) k)
    (concreteBitFunctional_one (manuscriptFactor k) k) bits draw

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
local notation "ρ" => maxDensity D

/-- Concrete exact-field weighted tracial soundness and full-output equality. -/
theorem concrete_soundness (ξ : PMF (Fin k))
    (A : AliceQuestion F₀ k m₀ s₀ → POVM (Coefficients F₀ s₀) D)
    (B : BobFieldQuestion F₀ k m₀ s₀ → POVM F₀ D) (Bob : Fin k → POVM Bit D) :
    ∃ M : POVM (Fin k → Bit) D, EndToEnd.IsProjPOVM M ∧
      EndToEnd.IsProjPOVM (transposePOVM M) ∧
      prob ρ M (transposePOVM M) (· ≠ ·) = 0 ∧
      bitRealExpect ξ (fun i => prob ρ M (Bob i) (fun a y => a i ≠ y)) ≤
        soundnessConstant * bitRealExpect (concreteTestLaw k ξ)
          (cvyQuantumLoss ρ (concreteBitFunctional (manuscriptFactor k) k) A B Bob) := by
  have hq := manuscriptField_quadratic k
  have hd := bitInnerDim_le_outerDegree k
  have hqs : 8 * (s₀ + 1) * (s₀ + 1) ^ 2 ≤ Fintype.card F₀ := by
    apply le_trans _ hq
    gcongr; omega
  have hqb : 8 * (m₀ + 1) * (b₀ + 1) ^ 2 ≤ Fintype.card F₀ := by
    apply le_trans _ hq
    gcongr; omega
  exact soundness ξ (bitOuterDim_pos k) (bitInnerDim_pos k) (by rfl)
    (Or.inr hqs) (Or.inr hqb) (concreteLocations k) (concreteBitFunctional (manuscriptFactor k) k)
      A B Bob

end Concrete

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted
