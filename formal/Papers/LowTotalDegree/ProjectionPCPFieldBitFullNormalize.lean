module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitFullMass
public import Papers.LowTotalDegree.ProjectionPCPFieldBitLawNormalize
import Mathlib.Tactic

/-! All rational short-game masses are nonnegative and have total
mass one, with no assumption on the satisfiability of the input. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitFullNormalize

open Finset ProjectionPCPFieldSampler
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitDual
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPFieldBitFullMass ProjectionPCPFieldBitLawNormalize
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortOccurrence
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Widths" => (Width k : Name F m ℓ s → Type)
local notation "Row" => Constraint Widths

theorem uniformMass_nonneg {A : Type} [DecidableEq A] (u : Finset A) (a : A) :
    0 ≤ uniformMass u a := by
  unfold uniformMass
  split <;> positivity

omit [Algebra Bit F] in
theorem jobMass_nonneg (j : Job F m ℓ) : 0 ≤ jobMass j := by
  cases j <;> unfold jobMass <;> positivity

omit [Algebra Bit F] in
theorem drawMass_nonneg (r : Draw F m ℓ s) : 0 ≤ drawMass C r := by
  have h : (0 : ℚ) ≤ 1 / 3 := by norm_num
  cases r with
  | line j l t =>
    exact mul_nonneg (mul_nonneg (mul_nonneg h (jobMass_nonneg j))
      (uniformMass_nonneg univ l)) (uniformMass_nonneg univ t)
  | inner j t w u =>
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h (jobMass_nonneg j))
      (uniformMass_nonneg (outerParameters C j) t)) (uniformMass_nonneg univ w))
      (uniformMass_nonneg (innerAllowed C j) u)
  | outer j t w =>
    exact mul_nonneg (mul_nonneg (mul_nonneg h (jobMass_nonneg j))
      (uniformMass_nonneg (outerParameters C j) t)) (uniformMass_nonneg univ w)

omit [Algebra Bit F] in
theorem coinMass_nonneg (e : Coin C s k) : 0 ≤ coinMass C e := by
  unfold coinMass
  exact div_nonneg (div_nonneg (drawMass_nonneg C _) (by positivity)) (by positivity)

theorem occurrenceMass_nonneg (a : OccurrenceCoin basis C read hs hRead sign) :
    0 ≤ occurrenceMass basis C read hs hRead sign a := by
  unfold occurrenceMass
  exact div_nonneg (coinMass_nonneg C _) (by positivity)

theorem shortMass_nonneg (a : ShortCoin basis C read hs hRead sign) :
    0 ≤ shortMass basis C read hs hRead sign a := by
  have h₃ : (0 : ℚ) ≤ 3 := by norm_num
  have h₂ : (0 : ℚ) ≤ 2 := by norm_num
  rcases a with a | a | a
  · exact div_nonneg
      (div_nonneg (div_nonneg (div_nonneg (drawMass_nonneg C _) h₃) h₂) (Nat.cast_nonneg _)) h₃
  · exact div_nonneg
      (div_nonneg (div_nonneg (occurrenceMass_nonneg basis C read hs hRead sign _) h₃)
        (Nat.cast_nonneg _)) h₃
  · exact div_nonneg (occurrenceMass_nonneg basis C read hs hRead sign _) h₃

include basis read hs hRead sign in
theorem constraintCoin_mass_one (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hq : 4 < Fintype.card F) : (∑ e : Coin C s k, coinMass C e) = 1 := by
  have h := constraintAverage_eq_sum basis C read hs hRead sign hk (fun _ _ => 1)
  rw [constraintAverage_const C basis read hs hRead sign hk hm hℓ hq] at h
  have hh : (↑(∑ e : Coin C s k, coinMass C e) : ℝ) = 1 := by
    simpa only [mul_one, ← Rat.cast_sum] using h.symm
  exact_mod_cast hh

theorem occurrenceCoin_mass_one (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hq : 4 < Fintype.card F) :
    (∑ e : OccurrenceCoin basis C read hs hRead sign, occurrenceMass basis C read hs hRead sign e)
      = 1 := by
  have h := occurrenceAverage_eq_sum basis C read hs hRead sign hk (fun _ _ _ => 1)
  rw [occurrenceAverage_const C basis read hs hRead sign hk hm hℓ hq] at h
  have hh : (↑(∑ e : OccurrenceCoin basis C read hs hRead sign,
      occurrenceMass basis C read hs hRead sign e) : ℝ) = 1 := by
    simpa only [mul_one, ← Rat.cast_sum] using h.symm
  exact_mod_cast hh

private theorem unit_nonzero {J : Type} [DecidableEq J] (j : J) : unitBit j ≠ 0 := by
  intro h
  have he := congrFun h j
  simp [unitBit] at he

private theorem orderedPair_nonempty_aux {J : Type} [Fintype J]
    (hJ : 2 ≤ Fintype.card J) : Nonempty (OrderedPair J Bit) := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hJ
  let p : Point J Bit := ⟨unitBit a, unit_nonzero a⟩
  let r : Point J Bit := ⟨unitBit b, unit_nonzero b⟩
  refine ⟨⟨(p, r), ?_⟩⟩
  intro h
  have he := congrFun (congrArg Subtype.val h) a
  change unitBit a a = unitBit b a at he
  simp [unitBit, hab] at he

omit [Algebra Bit F] in
theorem orderedPair_nonempty (hk : 2 ≤ k) (i : Name F m ℓ s) :
    Nonempty (OrderedPair (Width k i) Bit) :=
  orderedPair_nonempty_aux (width_card_ge hk i)

omit [Algebra Bit F] in
theorem partner_nonempty (hk : 2 ≤ k) (i : Name F m ℓ s) (r : Point (Width k i) Bit) :
    Nonempty (Partner r) := by
  let p := Classical.choice (orderedPair_nonempty hk i)
  by_cases h : p.val.1 = r
  · exact ⟨⟨p.val.2, fun he => p.property (h.trans he.symm)⟩⟩
  · exact ⟨⟨p.val.1, h⟩⟩

omit [Algebra Bit F] in
theorem uniformMean_one (hs' : 0 < s) (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hq : 4 < Fintype.card F) :
    uniformMean (k := k) (s := s) C (fun _ => 1) = 1 := by
  have h (r : Draw F m ℓ s) (i : Fin 2) :
      (𝔼 _ : OrderedPair (Width k (endpoint C r i)) Bit, 𝔼 _ : Fin 3, (1 : ℝ)) = 1 := by
    let _ := orderedPair_nonempty hk (endpoint C r i)
    simp only [Fintype.expect_const]
  have he (r : Draw F m ℓ s) :
      (𝔼 i : Fin 2, 𝔼 _ : OrderedPair (Width k (endpoint C r i)) Bit,
        𝔼 _ : Fin 3, (1 : ℝ)) = 1 := by
    calc
      _ = (𝔼 _ : Fin 2, (1 : ℝ)) := Finset.expect_congr rfl (fun i _ => h r i)
      _ = _ := Fintype.expect_const _
  unfold uniformMean
  simp only [he]
  exact drawAverage_const C hm hℓ hs' hq 1

theorem repairMean_one (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F) :
    repairMean basis C read hs hRead sign (fun _ => 1) = 1 := by
  have h (c : Row) (i : Fin c.kind.arity) :
      (𝔼 _ : Partner (c.position i).2, 𝔼 _ : Fin 3, (1 : ℝ)) = 1 := by
    let _ := partner_nonempty hk (c.position i).1 (c.position i).2
    simp only [Fintype.expect_const]
  unfold repairMean
  simp only [h]
  exact occurrenceAverage_const C basis read hs hRead sign hk hm hℓ hq 1

theorem testedMean_one (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F) :
    testedMean basis C read hs hRead sign (fun _ => 1) = 1 :=
  occurrenceAverage_const C basis read hs hRead sign hk hm hℓ hq 1

theorem shortMass_one (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F) :
    (∑ a : ShortCoin basis C read hs hRead sign, shortMass basis C read hs hRead sign a) = 1 := by
  have he := shortAverage_eq_sum basis C read hs hRead sign hk (fun _ => 1)
  unfold shortAverage at he
  rw [uniformMean_one C hs hk hm hℓ hq, repairMean_one basis C read hs hRead sign hk hm hℓ hq,
    testedMean_one basis C read hs hRead sign hk hm hℓ hq] at he
  norm_num only [mul_one] at he
  have h : (↑(∑ a : ShortCoin basis C read hs hRead sign,
      shortMass basis C read hs hRead sign a) : ℝ) = 1 := by
    simpa only [Rat.cast_sum] using he.symm
  exact_mod_cast h

end Papers.LowTotalDegree.ProjectionPCPFieldBitFullNormalize

