module

public import Papers.LowTotalDegree.BCSHalting.BaseAffineProjectors
public import Papers.LowTotalDegree.BCSHalting.RepetitionTheorem

/-! The Section 9 reduction applied to the actual base LCS game:
the same output verifier has perfect completeness and numerical soundness
under the respective input-side assumptions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseToRevisedVerifier

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open RepetitionGapArithmetic RepetitionIntegration ReweightedVerifierSoundness
open scoped BigOperators

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2]
  [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

def copyCount (V : Type) [Fintype V] (C g : ℚ) : ℕ :=
  count C g (Fintype.card (Fin (Fintype.card V) → ZMod 2) * Fintype.card (Fin 1 → ZMod 2))

omit [LinearOrder V] in
theorem copyCount_pos (C g : ℚ) (hC : 0 < C) (hg : 0 < g) : 0 < copyCount V C g :=
  (count_spec C g _ hC hg (Nat.mul_pos Fintype.card_pos Fintype.card_pos)).1

theorem baseWidth (D : BaseGame.Layout X V) (x : X) :
    (BaseAffineData.data D).width x ≤ Fintype.card V :=
  Finset.card_le_univ _

theorem repeatedWidth (D : BaseGame.Layout X V) {n : ℕ} (xs : Fin n → X) :
    (RepeatedAffineData.data (BaseAffineData.data D) n).width xs ≤ n * Fintype.card V := by
  change RepeatedAffineData.width (BaseAffineData.data D) xs ≤ _
  rw [RepeatedAffineData.width_eq]
  calc
    _ ≤ ∑ _i : Fin n, Fintype.card V := Finset.sum_le_sum fun i _ => baseWidth D (xs i)
    _ = _ := by simp

set_option synthInstance.maxSize 260 in
noncomputable abbrev output (D : BaseGame.Layout X V) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :
    Game (Equation (Variable (F := F)
      (RepeatedAffineData.data (BaseAffineData.data D) (copyCount V C g))))
      (Variable (F := F) (RepeatedAffineData.data (BaseAffineData.data D) (copyCount V C g)))
      Answer Bool :=
  mainTexVerifier (F := F) (RepeatedAffineData.data (BaseAffineData.data D) (copyCount V C g))
    (repeatedWidth D) (copyCount_pos C g hC hg)

omit [CharP F 2] [Algebra (ZMod 2) F] in
theorem repeated_value_eq (D : BaseGame.Layout X V) (n : ℕ) :
    entangledValue (AffineGameReuse.asGame (RepeatedAffineData.data (BaseAffineData.data D) n)
      (repeatedWidth D)) =
      entangledValue ((AffineGameReuse.asGame (BaseAffineData.data D) (baseWidth D)).repeat n) :=
  RepeatedAffineData.entangledValue_eq (BaseAffineData.data D) (baseWidth D) (repeatedWidth D)

set_option synthInstance.maxSize 260 in
theorem output_perfect (D : BaseGame.Layout X V) (C g : ℚ) (hC : 0 < C) (hg : 0 < g)
    {m : ℕ} (hm : 0 < m) (S : BaseGame.OperatorSolution D m) :
    ∃ T : Strategy (output (F := F) D C g hC hg), T.winProbability = 1 := by
  exact ConcreteVerifierPerfect.exists_perfect (repeatedWidth D) (copyCount_pos C g hC hg)
    (pow_pos hm _) (AffineProjectorTensor.repeatProjectors (BaseAffineData.affineProjectors S) _)
    (199/200) (1/400) (1/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option synthInstance.maxSize 260 in
/-- One coefficient works for every encoded input, including across
different finite base question alphabets. -/
theorem exists_uniform_output_sound : ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧
    ∀ {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
        [Algebra (ZMod 2) F] [CharP F 2]
        [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X],
      ∀ (D : BaseGame.Layout X V) (g : ℚ) (hg : 0 < g),
      (g : ℝ) ≤ 1 - entangledValue (BaseGame.game D) →
      entangledValue (output (F := F) D C g hC hg) ≤ 914 / 1000 := by
  obtain ⟨C, hC, hhalf, hs⟩ := exists_uniform_count_sound
  refine ⟨C, by exact_mod_cast hC, hhalf, ?_⟩
  intro F X V _ _ _ _ _ _ _ _ _ D g hg hgap
  apply mainTexVerifier_value_le
  rw [repeated_value_eq]
  refine (hs ⟨fun _ => 0⟩ ⟨fun _ => 0⟩ _ g (by exact_mod_cast hg) ?_).le
  rw [← BaseAffineData.entangledValue_eq D (baseWidth D)]
  exact hgap

set_option synthInstance.maxSize 260 in
/-- The same uniform bound specialized to fixed input alphabets. -/
theorem exists_output_sound : ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧
    ∀ (D : BaseGame.Layout X V) (g : ℚ) (hg : 0 < g),
      (g : ℝ) ≤ 1 - entangledValue (BaseGame.game D) →
      entangledValue (output (F := F) D C g hC hg) ≤ 914 / 1000 := by
  obtain ⟨C, hC, hhalf, hs⟩ := exists_uniform_output_sound
  exact ⟨C, hC, hhalf, fun D g hg hgap => hs (F := F) D g hg hgap⟩

end Papers.LowTotalDegree.BCSHalting.BaseToRevisedVerifier
