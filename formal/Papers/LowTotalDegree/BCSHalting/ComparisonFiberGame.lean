module

public import Papers.LowTotalDegree.BCSHalting.ComparisonFixedFiber
public import Papers.LowTotalDegree.BCSHalting.SampledComparisonGame

/-! Comparison equations at a fixed nonzero trace index and fixed spare coordinate.
The two left variable names are disjoint at this fixed spare coordinate. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonFiberGame

open Matrix QuantumParallelRepetition ComparisonRowSampling ComparisonOperatorCauchy
open ProjectiveLegalRows SampledComparisonGame TraceCharacter
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

variable {F X Y : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {b k : ℕ}

/-- On the fixed fiber the three name families are disjoint, so the received
variable selects the checked slot. The verifier never sends the slot coin. -/
def slot (j : Key X Y F b k) : Fin 3 :=
  j.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

omit [Fintype F] [Algebra (ZMod 2) F] [Fintype X] [Fintype Y] in
theorem slot_name (L : X → Y → Matrix (Fin k) (Fin b) F)
    (a : PositionedRow X Y F b k) : slot (name L a.2 a.1) = a.1 := by
  rcases a with ⟨i, ⟨x, y⟩, h, s⟩
  fin_cases i <;> rfl

noncomputable def mass (D : AffineGameReuse.Data X Y k) (a : PositionedRow X Y F b k) : ℝ :=
  weight (fun x y => (D.weight x y : ℝ)) a

noncomputable def rhs (D : AffineGameReuse.Data X Y k) (r : F) (a : Row X Y F b k) : Bool :=
  comparisonRhs (r • (fun i => algebraMap (ZMod 2) F (D.offset a.1.1 a.1.2 i))) a.2.2

noncomputable abbrev fiber (D : AffineGameReuse.Data X Y k) (r : F) :
    Game (Row X Y F b k) (Key X Y F b k) Answer Bool :=
  let L : X → Y → Matrix (Fin k) (Fin b) F := AffineGameReuse.paddedLinear D
  SampledComparisonGame.game (mass D)
    (weight_nonneg _ (fun x y => by exact_mod_cast D.nonnegative x y))
    (weight_normalized _ (by exact_mod_cast D.normalized))
    Prod.snd (fun a => name L a.2 a.1) (rhs D r) (fun _ => slot)

private theorem sign_selfAdjoint (a : Bool) : star (signBit a : ℂ) = (signBit a : ℂ) := by
  cases a <;> norm_num [signBit]

private theorem sign_sq (a : Bool) : (signBit a : ℂ) * (signBit a : ℂ) = 1 := by
  cases a <;> norm_num [signBit]

open Classical in
theorem fiber_legal_comparison (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    {r : F} (hr : r ≠ 0) (S : Strategy (fiber (b := b) D r))
    (hS : GameDilation.IsProjective S)
    (hlegal : ∀ x a, parity3 a ≠ rhs D r x → (S.aliceMeasurement x).effect a = 0) :
    let u := 2 * S.winProbability - 1
    let τ := √(entangledValue (AffineGameReuse.asGame D hb))
    1 - τ ≤ (10 + 4 * Real.sqrt 3) * (1 - S.winProbability) ∧
      2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ := by
  dsimp only
  let A (a : PositionedRow X Y F b k) :=
    observe (S.aliceMeasurement a.2) (fun z => (signBit (responseAtSlot z a.1) : ℂ))
  let B (j : Key X Y F b k) := observe (S.bobMeasurement j) (fun z => (signBit z : ℂ))
  have hpar (a : Row X Y F b k) :
      A (0, a) * A (1, a) * A (2, a) =
        vectorSign (r • (fun i => algebraMap (ZMod 2) F (D.offset a.1.1 a.1.2 i))) a.2.2 • 1 := by
    rw [← signBit_comparisonRhs]
    change A (0, a) * A (1, a) * A (2, a) = (signBit (rhs D r a) : ℂ) • 1
    apply observe_parity _ (hS.1 _)
    intro z hz
    have hh : parity3 z = rhs D r a := by
      by_contra! hn
      exact hz (hlegal _ _ hn)
    exact_mod_cast (signBit_parity3 z).trans (congrArg signBit hh)
  have hdA : S.alice_decidableEq = Classical.decEq S.Alice := Subsingleton.elim _ _
  have hdB : S.bob_decidableEq = Classical.decEq S.Bob := Subsingleton.elim _ _
  have ha (a) : A a * A a = 1 :=
    observe_square _ (hS.1 _) _ (fun _ => sign_sq _)
  have hb₂ (j) : B j * B j = 1 :=
    observe_square _ (hS.2 _) _ sign_sq
  rw [hdA] at ha hpar
  rw [hdB] at hb₂
  have h := fixed_fiber_comparison D hb S.state hr A B
    (fun _ => observe_hermitian _ _ (fun _ => sign_selfAdjoint _))
    (fun _ => observe_hermitian _ _ sign_selfAdjoint)
    ha hb₂
    (fun _ => observe_commute _ (hS.1 _) _ _)
    (fun _ => observe_commute _ (hS.1 _) _ _)
    (fun _ => observe_commute _ (hS.1 _) _ _) hpar
  have hscore :
      (∑ a, mass D a * expect S.state
        (A a ⊗ₖ B (name (AffineGameReuse.paddedLinear D) a.2 a.1))) =
        2 * S.winProbability - 1 := by
    have hh := sum_correlation_eq (mass D)
      (weight_nonneg _ (fun x y => by exact_mod_cast D.nonnegative x y))
      (weight_normalized _ (by exact_mod_cast D.normalized))
      Prod.snd (fun a => name (AffineGameReuse.paddedLinear D) a.2 a.1) (rhs D r)
      (fun _ => slot) S hlegal
    simpa only [correlation, slot_name, A, B] using! hh
  let u := ∑ a, mass D a * expect S.state
    (A a ⊗ₖ B (name (AffineGameReuse.paddedLinear D) a.2 a.1))
  change _ ≤ _ * ((1 - u) / 2) ∧ 2455 * u ^ 2 + 3267 * u - 4378 ≤ _ at h
  change u = _ at hscore
  rw [hscore, show (1 - (2 * S.winProbability - 1)) / 2 = 1 - S.winProbability by ring] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.ComparisonFiberGame
