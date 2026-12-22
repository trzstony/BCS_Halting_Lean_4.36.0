module

public import Papers.LowTotalDegree.ProjectionPCPCompactXOR
public import CslibFrontier.Foundations.Quantum.POVM
import Mathlib.Tactic

/-! Passage from the signed folded correlation to actual tripartite
finite-dimensional binary POVMs and their value suprema. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactBell

open Matrix QuantumParallelRepetition Cslib.BitString
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORReduction
open BCSHalting.ThreePlayerBellThresholds
open ProjectionPCPCompactXOR
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable (G : Game X Y A B) (π : X → Y → A → B) (a₀ : A) (b₀ : B)

section Raw

variable {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]

open Classical in
def rawBias (r : ℝ) (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
    (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
    (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃) : ℝ :=
  normalizedBias ρ (fun e : X × Y => G.questionWeight e.1 e.2)
    (fun e => π e.1 e.2) a₀ b₀ r
    (fun e f => (MA e.1 f).observable) (fun e f => (MB e.2 f).observable)
    (fun e f => (MC e.1 f).observable)

open Classical in
private theorem povm_contract {d : Type} [Fintype d] (M : Cslib.Quantum.POVM Bool d) :
    star M.observable * M.observable ≤ 1 := by
  change M.observableᴴ * M.observable ≤ 1
  rw [M.isHermitian_observable.eq]
  exact Matrix.le_iff.mpr M.posSemidef_one_sub_observable_mul_self

open Classical in
theorem bound_raw (r η : ℝ) (h : GoodQuantum G π a₀ b₀ r η)
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
    (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
    (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃) :
    |rawBias G π a₀ b₀ r ρ MA MB MC| ≤ η := by
  unfold GoodQuantum at h
  exact h (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) ρ
    (fun x f => (MA x f).observable) (fun y f => (MB y f).observable)
    (fun x f => (MC x f).observable)
    (fun x f => povm_contract (MA x f)) (fun y f => povm_contract (MB y f))
    (fun x f => povm_contract (MC x f)) (fun x f => (MC x f).isHermitian_observable)

open Classical in
def flipPOVM {d : Type} [Fintype d] (M : Cslib.Quantum.POVM Bool d) :
    Cslib.Quantum.POVM Bool d where
  effect b := M.effect (!b)
  posSemidef b := M.posSemidef (!b)
  sum_effect := by
    rw [Fintype.sum_bool]
    simpa only [Fintype.sum_bool, Bool.not_false, Bool.not_true, add_comm] using M.sum_effect

open Classical in
theorem flip_observable {d : Type} [Fintype d] (M : Cslib.Quantum.POVM Bool d) :
    (flipPOVM M).observable = -M.observable := by
  change M.effect true - M.effect false = -(M.effect false - M.effect true)
  abel

open Classical in
theorem flip_raw (r : ℝ) (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
    (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
    (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃) :
    rawBias G π a₀ b₀ r ρ (fun x f => flipPOVM (MA x f)) MB MC =
      -rawBias G π a₀ b₀ r ρ MA MB MC := by
  simp only [rawBias, flip_observable]
  exact normalized_flip_left ρ (fun e : X × Y => G.questionWeight e.1 e.2)
    (fun e => π e.1 e.2) a₀ b₀ r
    (fun e f => (MA e.1 f).observable) (fun e f => (MB e.2 f).observable)
    (fun e f => (MC e.1 f).observable)

end Raw

def pointState : DensityMatrix ((Unit × Unit) × Unit) :=
  ⟨1, Matrix.PosSemidef.one, by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_prod]
    norm_num⟩

open Classical in
private theorem point_observable {d : Type} [Fintype d] (b : Bool) :
    (@Cslib.Quantum.POVM.const d Bool _ _ (Classical.decEq d)
      (inferInstance : DecidableEq Bool) b).observable =
      signVal b • (1 : Matrix d d ℂ) := by
  cases b <;> simp [Cslib.Quantum.POVM.observable, Cslib.Quantum.POVM.const]

private theorem expect_smul_one {d : Type} [Fintype d] [DecidableEq d]
    (ρ : DensityMatrix d) (u : ℝ) :
    BCSHalting.ComparisonOperatorCauchy.expect ρ (u • (1 : Matrix d d ℂ)) = u := by
  simp only [BCSHalting.ComparisonOperatorCauchy.expect, Matrix.mul_smul,
    Matrix.trace_smul, ρ.trace_one, Complex.real_smul, mul_one, Complex.ofReal_re]

open Classical in
def deterministicPOVM (b : Bool) :
    @Cslib.Quantum.POVM Bool Unit inferInstance inferInstance (Classical.decEq Unit) :=
  @Cslib.Quantum.POVM.const Unit Bool _ _ (Classical.decEq Unit)
    (inferInstance : DecidableEq Bool) b

open Classical in
theorem point_bias (r : ℝ) (a : X → A) (b : Y → B) :
    rawBias G π a₀ b₀ r pointState
      (fun x f => deterministicPOVM (f.val (a x)))
      (fun y f => deterministicPOVM (f.val (b y)))
      (fun x f => deterministicPOVM (f.val (a x))) =
      ∑ q, coefficient G π a₀ b₀ r q * localCoordinateCorr a b q := by
  unfold rawBias normalizedBias coefficient
  apply Finset.sum_congr rfl
  intro q _
  simp only [displayedCorrelation, deterministicPOVM, point_observable,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    smul_smul, localCoordinateCorr, expect_smul_one]
  ring

open Classical in
def biasSet (r : ℝ) : Set ℝ := {s |
  ∃ (d₁ d₂ d₃ : Type) (f₁ : Fintype d₁) (f₂ : Fintype d₂) (f₃ : Fintype d₃),
    letI := f₁
    letI := f₂
    letI := f₃
    ∃ (ρ : DensityMatrix ((d₁ × d₂) × d₃))
      (MA : X → Rep a₀ → Cslib.Quantum.POVM Bool d₁)
      (MB : Y → Rep b₀ → Cslib.Quantum.POVM Bool d₂)
      (MC : X → Rep a₀ → Cslib.Quantum.POVM Bool d₃), rawBias G π a₀ b₀ r ρ MA MB MC = s}

def bellValue (r : ℝ) : ℝ := sSup (abs '' biasSet G π a₀ b₀ r)
def xorValue (r : ℝ) : ℝ := sSup ((fun y : ℝ => (1 + y) / 2) '' biasSet G π a₀ b₀ r)

open Classical in
theorem point_mem (r : ℝ) (a : X → A) (b : Y → B) :
    (∑ q, coefficient G π a₀ b₀ r q * localCoordinateCorr a b q) ∈ biasSet G π a₀ b₀ r := by
  exact ⟨Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, pointState,
    (fun x f => deterministicPOVM (f.val (a x))), (fun y f => deterministicPOVM (f.val (b y))),
    (fun x f => deterministicPOVM (f.val (a x))), point_bias G π a₀ b₀ r a b⟩

open Classical in
theorem bell_eq_xor (r : ℝ) (hb : BddAbove (biasSet G π a₀ b₀ r)) :
    bellValue G π a₀ b₀ r = 2 * xorValue G π a₀ b₀ r - 1 := by
  apply bell_value_eq_twice_win_sub_one _ ⟨_, point_mem G π a₀ b₀ r (fun _ => a₀) (fun _ => b₀)⟩ hb
  rintro _ ⟨d₁, d₂, d₃, f₁, f₂, f₃, ρ, MA, MB, MC, rfl⟩
  let _ := f₁
  let _ := f₂
  let _ := f₃
  exact ⟨d₁, d₂, d₃, f₁, f₂, f₃, ρ, (fun x f => flipPOVM (MA x f)), MB, MC,
    flip_raw G π a₀ b₀ r ρ MA MB MC⟩

open Classical in
theorem all_bias_le (r η : ℝ) (h : GoodQuantum G π a₀ b₀ r η) :
    ∀ b ∈ biasSet G π a₀ b₀ r, |b| ≤ η := by
  rintro _ ⟨d₁, d₂, d₃, f₁, f₂, f₃, ρ, MA, MB, MC, rfl⟩
  let _ := f₁
  let _ := f₂
  let _ := f₃
  exact bound_raw G π a₀ b₀ r η h ρ MA MB MC

theorem no_bounds (r η : ℝ) (hη : 0 ≤ η) (h : GoodQuantum G π a₀ b₀ r η) :
    bellValue G π a₀ b₀ r ≤ η ∧ xorValue G π a₀ b₀ r ≤ (1 + η) / 2 := by
  constructor
  · apply Real.sSup_le ?_ hη
    rintro _ ⟨y, hy, rfl⟩
    exact all_bias_le G π a₀ b₀ r η h y hy
  · apply Real.sSup_le ?_ (by positivity)
    rintro _ ⟨y, hy, rfl⟩
    linarith [(le_abs_self _).trans (all_bias_le G π a₀ b₀ r η h y hy)]

theorem bddBias (r : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (hg : ∀ x y a b, G.predicate x y a b = true ↔ b = π x y a) :
    BddAbove (biasSet G π a₀ b₀ r) := by
  let s := 1 - r ^ 2
  let η := 1 / s
  have hs : 0 < s := by dsimp [s]; nlinarith [mul_pos hr (sub_pos.mpr hr₁)]
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith [sq_nonneg r]
  have hη : 1 ≤ η := (le_div_iff₀ hs).2 (by simpa only [one_mul] using hs₁)
  have hmul : s * η = 1 := by simp [η, hs.ne']
  have hm : s * η ^ 2 = η := by rw [pow_two, ← mul_assoc, hmul, one_mul]
  have hgap : entangledValue G ≤ (1 - r ^ 2) * η ^ 2 :=
    (entangledValue_le_one G).trans (show 1 ≤ s * η ^ 2 by rwa [hm])
  have h : GoodQuantum G π a₀ b₀ r η :=
    good_of_gap G π a₀ b₀ hg r η hr hr₁ (zero_le_one.trans hη) hgap
  exact ⟨η, fun y hy => (le_abs_self y).trans (all_bias_le G π a₀ b₀ r η h y hy)⟩

theorem yes_bounds (p ε : ℝ)
    (hc : GoodClassical G π a₀ b₀ p ε)
    (hb : BddAbove (biasSet G π a₀ b₀ (1 - 2 * p))) :
    1 - ε ≤ xorValue G π a₀ b₀ (1 - 2 * p) ∧
      1 - 2 * ε ≤ bellValue G π a₀ b₀ (1 - 2 * p) := by
  obtain ⟨a, b, h⟩ := hc
  let r := 1 - 2 * p
  have hmons : Monotone (fun x : ℝ => (1 + x) / 2) := fun _ _ hxy => by linarith
  have hv : 1 - ε ≤ xorValue G π a₀ b₀ r :=
    h.trans (le_csSup (hmons.map_bddAbove hb) ⟨_, point_mem G π a₀ b₀ r a b, rfl⟩)
  exact ⟨hv, by rw [bell_eq_xor G π a₀ b₀ r hb]; linarith⟩

section Actual

open Cslib.Logic.PL Cslib.Complexity
open ProjectionPCPCompactGame ProjectionPCPCompactGraph ProjectionPCPGap

set_option maxHeartbeats 900000 in
-- The finite question subtypes must be identical throughout the folded protocol.
open Classical in
theorem folded_compact_values (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    ∃ (p : ℚ) (t : ℕ), 0 < (p : ℝ) ∧ (p : ℝ) ≤ ε ∧ (p : ℝ) < 1 / 2 ∧ 0 < t ∧
      ∀ (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3),
        let R := (wireGame φ hφ h₃).repeat t
        let P := repeatProject φ hφ h₃ t
        let r := 1 - 2 * (p : ℝ)
        (∑ q, |coefficient R P 0 0 r q|) = 1 ∧
        (bellValue R P 0 0 r = 2 * xorValue R P 0 0 r - 1) ∧
        (φ.Satisfiable → 1 - ε ≤ xorValue R P 0 0 r ∧ 1 - 2 * ε ≤ bellValue R P 0 0 r) ∧
        (φ ∈ (NonemptyGap (1 - gamma₀)).no →
          bellValue R P 0 0 r ≤ η ∧ xorValue R P 0 0 r ≤ (1 + η) / 2) := by
  obtain ⟨p, t, hp, hpε, hp₁, ht, hgame⟩ := folded_compact_promise ε η hε hη h
  refine ⟨p, t, hp, hpε, hp₁, ht, ?_⟩
  intro φ hφ h₃
  let R := (wireGame φ hφ h₃).repeat t
  let P := repeatProject φ hφ h₃ t
  let r := 1 - 2 * (p : ℝ)
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hb := bddBias R P 0 0 r hr hr₁ (repeated_graph φ hφ h₃ t)
  obtain ⟨hL, hY, hN⟩ := hgame φ hφ h₃
  refine ⟨hL, bell_eq_xor R P 0 0 r hb, ?_, ?_⟩
  · intro hSat
    exact yes_bounds R P 0 0 p ε (hY hSat) hb
  · intro hno
    exact no_bounds R P 0 0 r η hη.le (hN hno)

end Actual

end Papers.LowTotalDegree.ProjectionPCPCompactBell
