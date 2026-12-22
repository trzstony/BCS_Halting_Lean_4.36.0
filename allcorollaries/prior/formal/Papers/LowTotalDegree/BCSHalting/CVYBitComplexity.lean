module

public import Papers.LowTotalDegree.BCSHalting.CVYBitParameters
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Exact finite cardinalities and binary answer dimensions for the CVY bit
sampler. The raw-test cardinality bounds the number of supported tests. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

local notation "q" => Fintype.card F
local notation "L(" n ")" => Fintype.card (LocalVerifierSampler.Line F n)
local notation "J" => Fintype.card (OuterQuestion F k m)
local notation "A" => Fintype.card (AliceQuestion F k m s)
local notation "B" => Fintype.card (BobFieldQuestion F k m s)

/-- Canonical base and direction give an injection into ordered point pairs. -/
theorem bitLineCount_le (m : ℕ) : L(m) ≤ q ^ (2 * m) := by
  let f (l : LocalVerifierSampler.Line F m) :=
    (LocalVerifierSampler.base l, LocalVerifierSampler.direction l)
  have hf : Function.Injective f := by
    intro l l' he
    apply Subtype.ext
    rw [← LocalVerifierSampler.line_eq l, ← LocalVerifierSampler.line_eq l']
    exact congrArg (fun aw : Point F m × Point F m => EndToEnd.line aw.1 aw.2) he
  calc
    _ ≤ Fintype.card (Point F m × Point F m) := Fintype.card_le_of_injective f hf
    _ = q ^ (2 * m) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, two_mul, pow_add]

theorem bitOuterQuestion_card : J = L(m) + k * q ^ m := by
  simp only [OuterQuestion, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Point,
    Fintype.card_fun]

theorem bitAliceQuestion_card : A = J * (L(s) + q ^ (s + 1)) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Point, Fintype.card_fun, Fintype.card_fin, pow_succ]
  ring

theorem bitBobFieldQuestion_card : B = J * q ^ s + q ^ m := by
  simp only [BobFieldQuestion, Fintype.card_sum, Fintype.card_prod, Point, Fintype.card_fun,
    Fintype.card_fin]

theorem bitBobQuestion_card : Fintype.card (BobQuestion F k m s) = B + k := by
  rw [Fintype.card_sum, Fintype.card_fin]

theorem bitTest_card : Fintype.card (BitTest F k m s) = A * (B * q + k) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  ring

theorem bitPunctured_card : Fintype.card (NonzeroParameter F) = q - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun r : F => r = 0)
  simpa only [Fintype.card_subtype_eq] using h

theorem bitDraw_card : Fintype.card (BitDraw F k m s) = J * L(s) * q + J * q ^ (s + 2) := by
  have hq : 0 < q := Fintype.card_pos
  have hn : Fintype.card (Option (NonzeroParameter F)) = q := by
    rw [Fintype.card_option, bitPunctured_card]
    omega
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, hn]
  simp only [Point, Fintype.card_fun, Fintype.card_fin, pow_succ]
  ring

/-- Every Alice answer is one vector of s+1 field symbols, so the exact
binary dimension is (s+1) times the field extension degree. -/
theorem concreteBitAlice_finrank (C k : ℕ) :
    Module.finrank Bit (Coefficients (BitField C k) (bitInnerDim k)) =
      (bitInnerDim k + 1) * bitFieldExponent C k := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [GaloisField.finrank 2 (Nat.ne_of_gt (bitFieldExponent_pos C k))]
  simp

/-- Bob's scalar answers have the field's extension degree; the designated
bit questions have exactly one binary coordinate. -/
theorem concreteBitBob_finrank (C k : ℕ) :
    Module.finrank Bit (BitField C k) = bitFieldExponent C k ∧ Module.finrank Bit Bit = 1 :=
  ⟨GaloisField.finrank 2 (Nat.ne_of_gt (bitFieldExponent_pos C k)), Module.finrank_self Bit⟩

end Papers.LowTotalDegree.BCSHalting.CVY
