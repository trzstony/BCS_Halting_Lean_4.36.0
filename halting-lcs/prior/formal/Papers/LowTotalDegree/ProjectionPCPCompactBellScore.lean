module

public import Papers.LowTotalDegree.ProjectionPCPCompactBell
public import Papers.LowTotalDegree.ProjectionPCPCompactBorn
import Mathlib.Tactic

/-! Exact identification of the affine bias score with success in the
normalized XOR game, on any tripartite mixed state and binary POVMs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactBellScore

open Matrix QuantumParallelRepetition Cslib.BitString Finset
open ProjectionPCPCompactBorn ProjectionPCPCompactXOR ProjectionPCPCompactBell
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORReduction
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

def target (z : ℝ) : Bool := decide (z < 0)

theorem abs_mul_target (z : ℝ) : |z| * signVal (target z) = z := by
  by_cases hz : z < 0
  · simp [target, hz, abs_of_neg hz]
  · simp [target, hz, abs_of_nonneg (le_of_not_gt hz)]

section Score

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable (G : Game X Y A B) (π : X → Y → A → B) (a₀ : A) (b₀ : B)
variable {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]

open Classical in
def success (r : ℝ) (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
    (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
    (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃) : ℝ :=
  ∑ q : Displayed (X × Y) a₀ b₀, |coefficient G π a₀ b₀ r q| *
    acceptProb ρ (MA q.1.1 q.2.1) (MB q.1.2 q.2.2.1) (MC q.1.1 q.2.2.2)
      (target (coefficient G π a₀ b₀ r q))

open Classical in
theorem success_eq (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
    (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
    (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃) :
    success G π a₀ b₀ r ρ MA MB MC = (1 + rawBias G π a₀ b₀ r ρ MA MB MC) / 2 := by
  let w := coefficient G π a₀ b₀ r
  let corr (q : Displayed (X × Y) a₀ b₀) :=
    correlation ρ (MA q.1.1 q.2.1) (MB q.1.2 q.2.2.1) (MC q.1.1 q.2.2.2)
  have hterm (q : Displayed (X × Y) a₀ b₀) :
      |w q| * acceptProb ρ (MA q.1.1 q.2.1) (MB q.1.2 q.2.2.1) (MC q.1.1 q.2.2.2)
        (target (w q)) = (|w q| + w q * corr q) / 2 := by
    rw [accept_eq_bias, ← mul_div_assoc, mul_add, mul_one, ← mul_assoc, abs_mul_target]
  have hnorm : (∑ q, |w q|) = 1 := norm_one G π a₀ b₀ r hr hr₁
  calc
    _ = ∑ q, (|w q| + w q * corr q) / 2 := sum_congr rfl fun q _ => hterm q
    _ = _ := by
      rw [← sum_div, sum_add_distrib, hnorm]
      rfl

open Classical in
theorem success_le_one (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
    (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
    (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃) :
    success G π a₀ b₀ r ρ MA MB MC ≤ 1 := by
  rw [← norm_one G π a₀ b₀ r hr hr₁]
  apply sum_le_sum
  intro q _
  exact mul_le_of_le_one_right (abs_nonneg _) (accept_le_one ρ _ _ _ _)

open Classical in
theorem xorValue_le_one (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    xorValue G π a₀ b₀ r ≤ 1 := by
  apply Real.sSup_le ?_ zero_le_one
  rintro _ ⟨_, ⟨d₁', d₂', d₃', f₁, f₂, f₃, ρ, MA, MB, MC, rfl⟩, rfl⟩
  let _ := f₁
  let _ := f₂
  let _ := f₃
  change (1 + rawBias G π a₀ b₀ r ρ MA MB MC) / 2 ≤ 1
  rw [← success_eq G π a₀ b₀ r hr hr₁ ρ MA MB MC]
  exact success_le_one G π a₀ b₀ r hr hr₁ ρ MA MB MC

open Classical in
theorem xorValue_ge_half (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    1 / 2 ≤ xorValue G π a₀ b₀ r := by
  let z := ∑ q, coefficient G π a₀ b₀ r q * localCoordinateCorr (fun _ => a₀) (fun _ => b₀) q
  have hz : z ∈ biasSet G π a₀ b₀ r :=
    point_mem G π a₀ b₀ r (fun _ => a₀) (fun _ => b₀)
  have hbound : BddAbove ((fun y : ℝ => (1 + y) / 2) '' biasSet G π a₀ b₀ r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, ⟨a, b, c, fa, fb, fc, ρ, MA, MB, MC, rfl⟩, rfl⟩
    let _ := fa
    let _ := fb
    let _ := fc
    change (1 + rawBias G π a₀ b₀ r ρ MA MB MC) / 2 ≤ 1
    rw [← success_eq G π a₀ b₀ r hr hr₁ ρ MA MB MC]
    exact success_le_one G π a₀ b₀ r hr hr₁ ρ MA MB MC
  have hpos : |z| ∈ biasSet G π a₀ b₀ r := by
    by_cases h : 0 ≤ z
    · simpa only [abs_of_nonneg h] using hz
    · rw [abs_of_neg (lt_of_not_ge h)]
      rcases hz with ⟨a, b, c, fa, fb, fc, ρ, MA, MB, MC, hz⟩
      let _ := fa
      let _ := fb
      let _ := fc
      exact ⟨a, b, c, fa, fb, fc, ρ, (fun x f => flipPOVM (MA x f)), MB, MC,
        (flip_raw G π a₀ b₀ r ρ MA MB MC).trans (congrArg Neg.neg hz)⟩
  have hu := le_csSup hbound (show (1 + |z|) / 2 ∈ _ from ⟨_, hpos, rfl⟩)
  exact (by linarith [abs_nonneg z] : (1 : ℝ) / 2 ≤ (1 + |z|) / 2).trans hu

open Classical in
theorem trivial_factor_two (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    xorValue G π a₀ b₀ r / 2 ≤ 1 / 2 ∧ 1 / 2 ≤ xorValue G π a₀ b₀ r :=
  BCSHalting.ThreePlayerBellThresholds.xor_trivial_factor_two _
    (xorValue_ge_half G π a₀ b₀ r hr hr₁) (xorValue_le_one G π a₀ b₀ r hr hr₁)

end Score

end Papers.LowTotalDegree.ProjectionPCPCompactBellScore
