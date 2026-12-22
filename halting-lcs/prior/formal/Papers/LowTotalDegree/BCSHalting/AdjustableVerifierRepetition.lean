module

public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSoundness
public import Papers.LowTotalDegree.BCSHalting.BaseToRevisedVerifier
import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part08

/-! A single positive repetition coefficient works at every fixed
rational cap. The cap changes only the executable rational count. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRepetition

open QuantumParallelRepetition RepetitionGapArithmetic
open ReweightedVerifierSoundness BaseToRevisedVerifier ThreeVariableVerifierCore
open SampledComparisonGame
open AdjustableVerifierSoundness ComparisonAdjustableGap

def effectiveCoefficient (C cap : ℚ) : ℚ := C * min 1 cap

theorem effectiveCoefficient_pos (C cap : ℚ) (hC : 0 < C) (hcap : 0 < cap) :
    0 < effectiveCoefficient C cap := mul_pos hC (lt_min (by norm_num) hcap)

/-- Shrink the old rational coefficient by the cap if necessary. The
existing executable ceiling count then gives an exponential bound below
the requested cap, with no logarithms in the count itself. -/
theorem value_lt_cap (v c g δ M : ℝ) (C cap : ℚ) (n : ℕ)
    (hC : 0 < (C : ℝ)) (hCc : (C : ℝ) ≤ c) (hcap : 0 < (cap : ℝ))
    (hg : 0 < g) (hgδ : g ≤ δ) (hδ : δ ≤ 1) (hM : 1 ≤ M)
    (hn : 28 / ((effectiveCoefficient C cap : ℝ) * (g / M) ^ 13) ≤ (n : ℝ))
    (hv : v ≤ Real.exp (-(c * (δ ^ 13 / (δ + Real.log M)) * (n : ℝ)))) :
    v < (cap : ℝ) := by
  have heq : (effectiveCoefficient C cap : ℝ) = (C : ℝ) * min 1 (cap : ℝ) := by
    simp only [effectiveCoefficient, Rat.cast_mul, Rat.cast_min, Rat.cast_one]
  have hp : 0 < (effectiveCoefficient C cap : ℝ) * (g / M) ^ 13 := by
    rw [heq]
    exact mul_pos (mul_pos hC (lt_min (by norm_num) hcap))
      (pow_pos (div_pos hg (by positivity)) _)
  let t := c * (δ ^ 13 / (δ + Real.log M)) * (n : ℝ)
  have hm := gap_absorbs_alphabet g δ M M hg hgδ hδ hM le_rfl
  have hm' := mul_le_mul hCc hm (by positivity : 0 ≤ (g / M) ^ 13) (hC.trans_le hCc).le
  have hbound : (effectiveCoefficient C cap : ℝ) * (g / M) ^ 13 ≤
      (cap : ℝ) * (c * (δ ^ 13 / (δ + Real.log M))) := by
    rw [heq]
    calc
      (C : ℝ) * min 1 (cap : ℝ) * (g / M) ^ 13 =
          min 1 (cap : ℝ) * ((C : ℝ) * (g / M) ^ 13) := by ring
      _ ≤ (cap : ℝ) * (c * (δ ^ 13 / (δ + Real.log M))) :=
        mul_le_mul (min_le_right _ _) hm' (by positivity) (le_of_lt hcap)
  have h28 := (div_le_iff₀ hp).mp hn
  have ht : 1 / (cap : ℝ) ≤ t := by
    apply (div_le_iff₀ hcap).mpr
    calc
      (1 : ℝ) ≤ 28 := by norm_num
      _ ≤ (n : ℝ) * ((effectiveCoefficient C cap : ℝ) * (g / M) ^ 13) := h28
      _ ≤ (n : ℝ) * ((cap : ℝ) * (c * (δ ^ 13 / (δ + Real.log M)))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = t * (cap : ℝ) := by unfold t; ring
  have hx : 0 < Real.exp t := Real.exp_pos _
  have hstrict : 1 / (cap : ℝ) < Real.exp t :=
    ht.trans_lt ((lt_add_one t).trans_le (Real.add_one_le_exp t))
  have he : Real.exp (-t) < (cap : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (div_lt_iff₀ hx).mpr (by
      have h' := (div_lt_iff₀ hcap).mp hstrict
      rwa [mul_comm])
  exact hv.trans_lt he

/-- The checked unrestricted repetition theorem gives a single positive
rational coefficient across all caps and finite input alphabets. -/
theorem exists_uniform_count_lt_cap :
    ∃ C : ℚ, 0 < C ∧ (C : ℝ) ≤ 1 / 2 ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
        Nonempty A → Nonempty B → ∀ (G : Game X Y A B) (g cap : ℚ),
        0 < g → 0 < cap → (g : ℝ) ≤ 1 - entangledValue G →
        entangledValue (G.repeat
          (count (effectiveCoefficient C cap) g (Fintype.card A * Fintype.card B))) <
            (cap : ℝ) := by
  obtain ⟨c, hc, hrep⟩ := distributionUniformExponential
  obtain ⟨C, hC, hCc, hhalf⟩ := exists_rational_constant c hc
  refine ⟨C, by exact_mod_cast hC, hhalf, ?_⟩
  intro X Y A B _ _ _ _ hA hB G g cap hg hcap hgap
  let _ := hA
  let _ := hB
  let M := Fintype.card A * Fintype.card B
  have hM : 0 < M := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos := effectiveCoefficient_pos C cap (by exact_mod_cast hC) hcap
  obtain ⟨hn, hcount⟩ := count_spec _ g M hpos hg hM
  have hgp : 0 < (g : ℝ) := by exact_mod_cast hg
  have hrep' := hrep G hA hB (hgp.trans_le hgap) _ hn
  rw [← Nat.cast_mul] at hrep'
  exact value_lt_cap _ c g (1 - entangledValue G) M C cap _ hC hCc (by exact_mod_cast hcap)
    hgp hgap (sub_le_self _ (entangledValue_nonneg G)) hM' hcount
    (by simpa only [repeatedEntangledValue, neg_mul] using hrep')

section Base

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

/-- The ordinary base-game count at its adjusted coefficient. -/
def copyCountAt (V : Type) [Fintype V] (C cap g : ℚ) : ℕ :=
  copyCount V (effectiveCoefficient C cap) g

omit [LinearOrder V] in
theorem copyCountAt_pos (C cap g : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) :
    0 < copyCountAt V C cap g :=
  copyCount_pos _ _ (effectiveCoefficient_pos C cap hC hcap) hg

set_option synthInstance.maxSize 384 in
noncomputable abbrev output (D : BaseGame.Layout X V) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1) :
    Game (Equation (Variable (F := F)
      (RepeatedAffineData.data (BaseAffineData.data D) (copyCountAt V C cap g))))
      (Variable (F := F) (RepeatedAffineData.data (BaseAffineData.data D) (copyCountAt V C cap g)))
      Answer Bool :=
  verifier (F := F) (RepeatedAffineData.data (BaseAffineData.data D) (copyCountAt V C cap g))
    (repeatedWidth D) (copyCountAt_pos C cap g hC hcap hg) α hα hα₁

set_option synthInstance.maxSize 384 in
theorem output_perfect (D : BaseGame.Layout X V) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1)
    {m : ℕ} (hm : 0 < m) (S : BaseGame.OperatorSolution D m) :
    ∃ T : Strategy (output (F := F) D C cap g α hC hcap hg hα hα₁), T.winProbability = 1 :=
  AdjustableVerifierSoundness.exists_perfect _ (repeatedWidth D)
    (copyCountAt_pos C cap g hC hcap hg) α hα hα₁ (pow_pos hm _)
    (AffineProjectorTensor.repeatProjectors (BaseAffineData.affineProjectors S) _)

end Base

set_option synthInstance.maxSize 384 in
/-- For every fixed target between the limiting threshold and one, fix one
set of rational parameters for all inputs and all finite field models.
The base-game gap is a hypothesis supplied by the prior compiler. -/
theorem exists_uniform_adjustable_output_sound (target : ℝ)
    (ht : threshold < target) (ht₁ : target < 1) :
    ∃ C p' α cap : ℚ, ∃ (hC : 0 < C) (hcap : 0 < cap) (hα : 0 < α) (hα₁ : α < 1),
      threshold < (p' : ℝ) ∧
      ∀ {F X V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X],
        ∀ (D : BaseGame.Layout X V) (g : ℚ) (hg : 0 < g),
          (g : ℝ) ≤ 1 - entangledValue (BaseGame.game D) →
          entangledValue (output (F := F) D C cap g α hC hcap hg hα hα₁) ≤ target := by
  obtain ⟨p', α, cap, hp', hα, hα₁, hcap, hpar⟩ := exists_parameters target ht ht₁
  obtain ⟨C, hC, _, hrep⟩ := exists_uniform_count_lt_cap
  refine ⟨C, p', α, cap, hC, hcap, hα, hα₁, hp', ?_⟩
  intro F X V _ _ _ _ _ _ _ _ _ D g hg hgap
  have ht₀ : 0 ≤ target := by
    unfold threshold at ht
    linarith only [ht, root_pos]
  apply value_le _ _ _ _ cap _ _ ht₀ hpar
  rw [repeated_value_eq]
  refine (hrep ⟨fun _ => 0⟩ ⟨fun _ => 0⟩ _ g cap hg hcap ?_).le
  rw [← BaseAffineData.entangledValue_eq D (baseWidth D)]
  exact hgap

end Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRepetition
