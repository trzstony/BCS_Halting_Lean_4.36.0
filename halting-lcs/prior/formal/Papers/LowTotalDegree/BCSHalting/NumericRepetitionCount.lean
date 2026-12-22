module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumeric
public import Papers.LowTotalDegree.BCSHalting.BaseToRevisedVerifier
import Mathlib.Tactic

/-! The actual Section 9 repetition schedule in natural-number arithmetic.
The ceiling is exact, without reducing the positive rational codes. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericRepetitionCount

open Primrec Turing PrimitiveGaussianCodes PrimitiveGaussianRecursion
open BaseMachineGapNumeric BaseLayoutCountArithmetic HaltingCompiledGapOrdered

def positiveNumerator (r : RatCode) : ℕ := r.1 - r.2.1

theorem positiveNumerator_pos (r : RatCode) (hr : 0 < ratValue r) :
    0 < positiveNumerator r := by
  apply Nat.sub_pos_of_lt
  by_contra! h
  exact hr.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h))
    (Nat.cast_nonneg _))

theorem ratValue_eq (r : RatCode) (hr : 0 < ratValue r) :
    ratValue r = (positiveNumerator r : ℚ) / denominator r := by
  have h := positiveNumerator_pos r hr
  have hle : r.2.1 ≤ r.1 := (Nat.sub_pos_iff_lt.mp h).le
  unfold ratValue positiveNumerator
  rw [Nat.cast_sub hle]

def rawNumerator (C g : RatCode) (A : ℕ) : ℕ :=
  28 * denominator C * (denominator g * A) ^ 13

def rawDenominator (C g : RatCode) : ℕ :=
  positiveNumerator C * positiveNumerator g ^ 13

def countCode (C : RatCode) (p : RatCode × ℕ) : ℕ :=
  (rawNumerator C p.1 p.2 + rawDenominator C p.1 - 1) / rawDenominator C p.1

private theorem pow_rec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem countCode_rec : Primrec₂ countCode := by
  let U := RatCode × RatCode × ℕ
  have hC : Primrec fun z : U => denominator z.1 := denominator_rec.comp fst
  have hg : Primrec fun z : U => denominator z.2.1 := denominator_rec.comp (fst.comp snd)
  have hA : Primrec fun z : U => z.2.2 := snd.comp snd
  have hp : Primrec positiveNumerator := nat_sub.comp fst (fst.comp snd)
  have hn : Primrec fun z : U => rawNumerator z.1 z.2.1 z.2.2 :=
    nat_mul.comp (nat_mul.comp (const 28) hC) (pow_rec.comp (nat_mul.comp hg hA) (const 13))
  have hd : Primrec fun z : U => rawDenominator z.1 z.2.1 :=
    nat_mul.comp (hp.comp fst) (pow_rec.comp (hp.comp (fst.comp snd)) (const 13))
  exact nat_div.comp (nat_sub.comp (nat_add.comp hn hd) (const 1)) hd

private theorem ceil_nat_div (n d : ℕ) (hd : 0 < d) :
    (n + d - 1) / d = ⌈((n : ℚ) / d)⌉₊ := by
  apply eq_of_forall_ge_iff
  intro x
  rw [Nat.div_le_iff_le_mul_add_pred hd, Nat.ceil_le,
    div_le_iff₀ (show (0 : ℚ) < d by exact_mod_cast hd)]
  norm_cast
  rw [mul_comm x d]
  omega

theorem countCode_exact (C g : RatCode) (A : ℕ) (hC : 0 < ratValue C)
    (hg : 0 < ratValue g) :
    countCode C (g, A) = RepetitionGapArithmetic.count (ratValue C) (ratValue g) A := by
  have hD : 0 < rawDenominator C g := by
    unfold rawDenominator
    exact Nat.mul_pos (positiveNumerator_pos C hC) (pow_pos (positiveNumerator_pos g hg) _)
  unfold countCode RepetitionGapArithmetic.count
  rw [ceil_nat_div _ _ hD, Int.ceil_toNat]
  congr 1
  rw [ratValue_eq C hC, ratValue_eq g hg]
  unfold rawNumerator rawDenominator
  push_cast
  rw [div_div, div_pow, div_mul_div_comm, div_div_eq_mul_div, mul_assoc]

/-- The padded affine answer-alphabet product for a base system with v variables. -/
def answerSize (v : ℕ) : ℕ := 2 ^ v * 2

private theorem answerSize_rec : Primrec answerSize :=
  nat_mul.comp (pow_rec.comp (const 2) .id) (const 2)

theorem copyCount_eq (V : Type) [Fintype V] (C g : ℚ) :
    BaseToRevisedVerifier.copyCount V C g =
      RepetitionGapArithmetic.count C g (answerSize (Fintype.card V)) := by
  unfold BaseToRevisedVerifier.copyCount answerSize
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def numericVarCount (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : ℕ :=
  (dimensions (Fintype.card (PrecisionSignedCompiler.Alphabet n))
    (PrecisionSignedCompiler.signed n k hk M u).1).2.1

theorem numericVarCount_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (numericVarCount n k hk M) := by
  have h := (dimensions_rec (Fintype.card (PrecisionSignedCompiler.Alphabet n))).to_comp.comp
    (Computable.fst.comp (PrecisionSignedCompiler.signed_computable n k hk M))
  exact Computable.fst.comp (Computable.snd.comp h)

set_option maxSynthPendingDepth 45 in
theorem numericVarCount_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    numericVarCount n k hk M u =
      Fintype.card (MatrixMachineBase.Variable (n + 1)
        (MatrixMachineBase.signedRelators (n + 1)
          (PrecisionMachineChecks.checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) := by
  let R := MatrixMachineWitness.machineRelators (n + 1)
    (PrecisionMachineChecks.checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := MatrixMachineWitness.markedWord (n + 1)
  let r := involutory R W
  have hData := signed_metadata n k hk M u
  unfold numericVarCount dimensions
  dsimp only
  rw [hData.1, hData.2, ← card_var r, ← card_conj r]
  exact (card_finalVars r).symm

def copies (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) : ℕ :=
  countCode C (numericGap n k hk M u, answerSize (numericVarCount n k hk M u))

theorem copies_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) :
    Computable (copies n k hk M C) :=
  (countCode_rec.to_comp.comp (Computable.const C)
    ((numericGap_computable n k hk M).pair
      (answerSize_rec.to_comp.comp (numericVarCount_computable n k hk M))))

set_option maxSynthPendingDepth 45 in
theorem copies_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ)
    (hC : 0 < ratValue C) :
    copies n k hk M C u = BaseToRevisedVerifier.copyCount
      (MatrixMachineBase.Variable (n + 1)
        (MatrixMachineBase.signedRelators (n + 1)
          (PrecisionMachineChecks.checks n k hk (EJPrecisionBounds.bounds n) M u) M u))
      (ratValue C) (ratValue (numericGap n k hk M u)) := by
  rw [copies, countCode_exact _ _ _ hC (numericGap_pos n k hk M u),
    copyCount_eq, numericVarCount_exact]

end Papers.LowTotalDegree.BCSHalting.NumericRepetitionCount
