module

public import Papers.LowTotalDegree.BCSHalting.PrecisionListBudget
public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! The precision slack and the minimum of certificate tolerances on
primitive natural-number codes, with exact rational interpretation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitivePrecisionBudget

open Primrec PrimitiveGaussianCodes PrimitiveGaussianRecursion PrecisionListBudget

def ratLE (x y : RatCode) : Bool :=
  decide (x.1 * denominator y + y.2.1 * denominator x ≤
    y.1 * denominator x + x.2.1 * denominator y)

theorem ratLE_spec (x y : RatCode) : ratLE x y = true ↔ ratValue x ≤ ratValue y := by
  have hx : (0 : ℚ) < denominator x := by unfold denominator; positivity
  have hy : (0 : ℚ) < denominator y := by unfold denominator; positivity
  rw [ratLE, decide_eq_true_eq, ratValue, ratValue, div_le_div_iff₀ hx hy]
  have he : ∀ a b c d u v : ℚ,
      a * v + d * u ≤ c * u + b * v ↔ (a - b) * v ≤ (c - d) * u := by
    intro a b c d u v
    rw [sub_mul, sub_mul]
    constructor <;> intro h <;> linarith only [h]
  rw [← he]
  norm_cast

def minCode (x y : RatCode) : RatCode := if ratLE x y then x else y

theorem minCode_spec (x y : RatCode) : ratValue (minCode x y) = min (ratValue x) (ratValue y) := by
  unfold minCode
  split <;> rename_i h
  · exact (min_eq_left ((ratLE_spec x y).mp h)).symm
  · exact (min_eq_right (le_of_not_ge fun h' => h ((ratLE_spec x y).mpr h'))).symm

def slackCode (k N : ℕ) : RatCode := (1, 0, k ^ 2 * (N + 1) ^ 2 - 1)

theorem slackCode_spec {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ratValue (slackCode k N) = slack k N := by
  have h : 1 ≤ k ^ 2 * (N + 1) ^ 2 := by
    change 0 < k ^ 2 * (N + 1) ^ 2
    positivity
  simp [ratValue, slackCode, denominator, slack, Nat.sub_add_cancel h]

theorem slackCode_eq_ofRat {k : ℕ} (hk : 0 < k) (N : ℕ) :
    slackCode k N = ofRat (slack k N) := by
  have h : 0 < k ^ 2 * (N + 1) ^ 2 := by positivity
  have he : slack k N = ((k ^ 2 * (N + 1) ^ 2 : ℕ) : ℚ)⁻¹ := by
    unfold slack
    push_cast
    rw [one_div]
  rw [he]
  unfold slackCode ofRat
  rw [Rat.inv_natCast_num_of_pos h, Rat.inv_natCast_den_of_pos h]
  rfl

def toleranceCode (k N : ℕ) (l : List RatCode) : RatCode := l.foldl minCode (slackCode k N)

private theorem fold_min_spec (x : RatCode) (l : List RatCode) :
    ratValue (l.foldl minCode x) = (l.map ratValue).foldl min (ratValue x) := by
  induction l generalizing x with
  | nil => rfl
  | cons r l ih => simp [ih, minCode_spec]

theorem toleranceCode_spec {k : ℕ} (hk : 0 < k) (N : ℕ) (l : List RatCode) :
    ratValue (toleranceCode k N l) = tolerance k N (l.map ratValue) := by
  rw [toleranceCode, fold_min_spec, slackCode_spec hk, tolerance]

theorem ratLE_rec : Primrec₂ ratLE := by
  have d₁ : Primrec (fun x : RatCode × RatCode => denominator x.1) := denominator_rec.comp fst
  have d₂ : Primrec (fun x : RatCode × RatCode => denominator x.2) := denominator_rec.comp snd
  have p₁ : Primrec (fun x : RatCode × RatCode => x.1.1) := fst.comp fst
  have p₂ : Primrec (fun x : RatCode × RatCode => x.2.1) := fst.comp snd
  have n₁ : Primrec (fun x : RatCode × RatCode => x.1.2.1) := fst.comp (snd.comp fst)
  have n₂ : Primrec (fun x : RatCode × RatCode => x.2.2.1) := fst.comp (snd.comp snd)
  exact (nat_le.comp (nat_add.comp (nat_mul.comp p₁ d₂) (nat_mul.comp n₂ d₁))
    (nat_add.comp (nat_mul.comp p₂ d₁) (nat_mul.comp n₁ d₂))).decide

theorem minCode_rec : Primrec₂ minCode := by
  apply (Primrec.cond ratLE_rec fst snd).of_eq
  intro x
  unfold minCode
  cases ratLE x.1 x.2 <;> rfl

theorem slackCode_rec : Primrec₂ slackCode := by
  have h : Primrec fun z : ℕ × ℕ => z.1 ^ 2 * (z.2 + 1) ^ 2 - 1 := by
    simp only [pow_two]
    exact nat_sub.comp (nat_mul.comp (nat_mul.comp fst fst)
      (nat_mul.comp (succ.comp snd) (succ.comp snd))) (const 1)
  exact (const 1).pair ((const 0).pair h)

theorem toleranceCode_rec {A : Type} [Primcodable A] (k N : A → ℕ) (l : A → List RatCode)
    (hk : Primrec k) (hN : Primrec N) (hl : Primrec l) :
    Primrec fun a => toleranceCode (k a) (N a) (l a) :=
  list_foldl hl (slackCode_rec.comp hk hN) ((minCode_rec.comp (fst.comp snd) (snd.comp snd)).to₂)

end Papers.LowTotalDegree.BCSHalting.PrimitivePrecisionBudget
