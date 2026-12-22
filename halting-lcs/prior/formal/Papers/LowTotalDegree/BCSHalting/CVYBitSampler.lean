module

public import Papers.LowTotalDegree.BCSHalting.CVYBitLifting
public import Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Exact private-draw and visible-question model for Lemma cvy:bits.
The tests use the confidence branches in the manuscript, not a uniform law
on the union of the branch supports. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Point (F : Type) (m : ℕ) := Fin m → F
abbrev Coefficients (F : Type) (s : ℕ) := Fin (s + 1) → F
abbrev NonzeroParameter (F : Type) [Zero F] := {t : F // t ≠ 0}

instance {F : Type} [Field F] : Nonempty (NonzeroParameter F) :=
  ⟨⟨1, one_ne_zero⟩⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

abbrev OuterQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m : ℕ) :=
  LocalVerifierSampler.Line F m ⊕ (Fin k × Point F m)

abbrev AliceQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m s : ℕ) :=
  (OuterQuestion F k m × LocalVerifierSampler.Line F s) ⊕
    (OuterQuestion F k m × F × Point F s)

abbrev BobFieldQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m s : ℕ) :=
  (OuterQuestion F k m × Point F s) ⊕ Point F m

abbrev BobQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m s : ℕ) :=
  BobFieldQuestion F k m s ⊕ Fin k

/-- An ordinary inner line, or a probe with an optional hidden nonzero parameter.
An absent parameter is the direct outer-point or bit comparison. -/
abbrev BitDraw (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m s : ℕ) :=
  (OuterQuestion F k m × LocalVerifierSampler.Line F s × F) ⊕
    ((OuterQuestion F k m × F × Point F s) × Option (NonzeroParameter F))

/-- A scalar test stores Alice's evaluation parameter privately; a bit test
always evaluates Alice at zero before applying the binary functional. -/
abbrev BitTest (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m s : ℕ) :=
  (AliceQuestion F k m s × BobFieldQuestion F k m s × F) ⊕
    (AliceQuestion F k m s × Fin k)

def testAlice : BitTest F k m s → AliceQuestion F k m s
  | .inl r => r.1
  | .inr r => r.1

def testBob : BitTest F k m s → BobQuestion F k m s
  | .inl r => .inl r.2.1
  | .inr r => .inr r.2

noncomputable def outerBase (locations : Fin k → Point F m) : OuterQuestion F k m → Point F m
  | .inl l => LocalVerifierSampler.base l
  | .inr p => locations p.1

noncomputable def outerStep : OuterQuestion F k m → Point F m
  | .inl l => LocalVerifierSampler.direction l
  | .inr p => p.2

noncomputable def outerPoint (locations : Fin k → Point F m) (j : OuterQuestion F k m) (t : F) :
    Point F m := outerBase locations j + t • outerStep j

def momentPoint (s : ℕ) (t : F) : Point F s := fun i => t ^ (2 ^ i.val)

def probePoint (t : F) (z : Point F s) (u : F) : Point F s :=
  momentPoint s t + u • z

/-- The checked comparison for each private draw. In a probe, Alice always
sees precisely the tuple (j,t,z) regardless of the hidden comparison. -/
noncomputable def testForDraw (locations : Fin k → Point F m) :
    BitDraw F k m s → BitTest F k m s
  | .inl (j, l, u) => .inl (.inl (j, l), .inl (j, LocalVerifierSampler.point l u), u)
  | .inr ((j, t, z), some u) => .inl (.inr (j, t, z), .inl (j, probePoint t z u.val), u.val)
  | .inr ((j, t, z), none) =>
    match j with
    | .inl l => .inl (.inr (.inl l, t, z), .inr (outerPoint locations (.inl l) t), 0)
    | .inr (i, v) =>
      if t = 0 then .inr (.inr (.inr (i, v), t, z), i)
      else .inl (.inr (.inr (i, v), t, z), .inr (outerPoint locations (.inr (i, v)) t), 0)

/-- Uniform probability mass on a nonempty finite type. -/
noncomputable def bitUniform (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

@[simp]
theorem bitUniform_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    bitUniform α x = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- Choose geometric lines and pointed directions with probability one half
each, including zero directions in the pointed branch. -/
noncomputable def outerLaw (hk : 0 < k) (hm : 0 < m) : PMF (OuterQuestion F k m) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI := LocalVerifierSampler.line_nonempty (F := F) hm
  (bitUniform Bool).bind fun branch =>
    if branch then (bitUniform (LocalVerifierSampler.Line F m)).map Sum.inl
    else (bitUniform (Fin k)).bind fun i =>
      (bitUniform (Point F m)).map fun v => Sum.inr (i, v)

/-- An ordinary probe uses every parameter uniformly. A pointed probe mixes
zero and the uniform nonzero parameter with equal weights. -/
noncomputable def probeParameterLaw : OuterQuestion F k m → PMF F
  | .inl _ => bitUniform F
  | .inr _ => (bitUniform Bool).bind fun atZero =>
      if atZero then PMF.pure 0 else (bitUniform (NonzeroParameter F)).map Subtype.val

/-- The probability law of the exact manuscript sampler, before exposing
questions. Draws below distinct binds are independent conditional on the
explicitly shared labels. -/
noncomputable def bitDrawLaw (hk : 0 < k) (hm : 0 < m) (hs : 0 < s) :
    PMF (BitDraw F k m s) :=
  letI := LocalVerifierSampler.line_nonempty (F := F) hs
  (outerLaw hk hm).bind fun j => (bitUniform Bool).bind fun localTest =>
    if localTest then
      (bitUniform (LocalVerifierSampler.Line F s)).bind fun l =>
      (bitUniform F).map fun u => Sum.inl (j, l, u)
    else
      (probeParameterLaw j).bind fun t =>
        (bitUniform (Point F s)).bind fun z =>
          (bitUniform Bool).bind fun hidden =>
            if hidden then
              (bitUniform (NonzeroParameter F)).map fun u => Sum.inr ((j, t, z), some u)
            else PMF.pure (Sum.inr ((j, t, z), none))

noncomputable def bitTestLaw (locations : Fin k → Point F m) (hk : 0 < k) (hm : 0 < m)
    (hs : 0 < s) : PMF (BitTest F k m s) :=
  (bitDrawLaw hk hm hs).map (testForDraw locations)

/-- An answer is the entire vector of coefficients, including zero leading
coefficients. Reading it at any fixed parameter is a field-linear map. -/
noncomputable def coefficientEval (s : ℕ) (t : F) : Coefficients F s →ₗ[F] F :=
  ∑ i : Fin (s + 1), (LinearMap.proj i).smulRight (t ^ i.val)

omit [Fintype F] [DecidableEq F] in
theorem coefficientEval_apply (p : Coefficients F s) (t : F) :
    coefficientEval s t p = ∑ i : Fin (s + 1), p i * t ^ i.val := by
  simp [coefficientEval, smul_eq_mul]

noncomputable def coefficientVector (s : ℕ) : Polynomial F →ₗ[F] Coefficients F s :=
  LinearMap.pi fun i => Polynomial.lcoeff F i.val

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem coefficientVector_apply (p : Polynomial F) (i : Fin (s + 1)) :
    coefficientVector s p i = p.coeff i.val := rfl

omit [Fintype F] [DecidableEq F] in
theorem coefficientEval_coefficientVector (p : Polynomial F) (hp : p.natDegree ≤ s) (t : F) :
    coefficientEval s t (coefficientVector s p) = p.eval t := by
  rw [coefficientEval_apply]
  simp only [coefficientVector_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => p.coeff n * t ^ n)]
  conv_rhs => rw [p.as_sum_range' (s + 1) (Nat.lt_succ_of_le hp), Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

/-- Win predicate expressed in the two exact comparison spaces. Neither
strategy is supplied with the hidden parameter or the other question. -/
def bitAccepts (lambda : F → Bit) (alice : AliceQuestion F k m s → Coefficients F s)
    (bobField : BobFieldQuestion F k m s → F) (bobBit : Fin k → Bit) :
    BitTest F k m s → Prop
  | .inl (a, b, u) => coefficientEval s u (alice a) = bobField b
  | .inr (a, i) => lambda (coefficientEval s 0 (alice a)) = bobBit i

end Papers.LowTotalDegree.BCSHalting.CVY
