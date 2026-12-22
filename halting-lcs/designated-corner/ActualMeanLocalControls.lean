import ActualSelectedRelativeCommutant
import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLocalize

set_option autoImplicit false

/-! The Step 4 two-sided rank-model estimates localize for the *mean*
over a growing finite family. The cost is averaged before the number of
coefficient labels can enter the bound. -/
namespace HaltingLCS.ActualSelectedBlock

open Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open CornerWordTransport BlockDiagonalGap CenterRankExpectation
open CenterRankExpectationLocalize CenterRankClassAlgebra UniformWordProjections
open EffectiveMatrixSOS UniformWordMatrix SlofstraSixRows ALTNormalizedCoarea ALTMatrixCoarea
open BlockDiagonalContractions BlockDiagonalEnergy
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

noncomputable section

variable {I J Y S : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype Y] [Fintype S] [Nonempty S]
local notation "M₀" => Matrix I I ℂ
local notation "D" => (Fintype.card I : ℝ)
local notation "N" => (Fintype.card S : ℝ)

def meanEnergy (U : S → unitary M₀) (X : M₀) : ℝ :=
  𝔼 s, HaltingLCS.CenterWalk.rootEnergy (U s) X

def editMeanCost (U V : S → unitary M₀) : ℝ := 8 * (𝔼 s, hsDistance (U s) (V s))

theorem energy_mean_change (U V : S → unitary M₀) (X : M₀)
    (hXl : (1 - Xᴴ * X).PosSemidef) (hXr : (1 - X * Xᴴ).PosSemidef) :
    |meanEnergy U X - meanEnergy V X| ≤ editMeanCost U V := by
  have hh (W : S → unitary M₀) : meanEnergy W X = energy W X / D / N := by
    unfold meanEnergy energy HaltingLCS.CenterWalk.rootEnergy
    simp_rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ D), Fintype.expect_eq_sum_div_card,
      Finset.sum_div]
  have hg := div_le_div_of_nonneg_right (energy_compare U V X hXl hXr) (by positivity : 0 ≤ N)
  rw [hh, hh, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ N)]
  apply hg.trans_eq
  rw [cost, editMeanCost, Fintype.expect_eq_sum_div_card, mul_div_assoc]

omit [Nonempty S] in
theorem edit_to_block_mean (U : S → unitary M₀) {q : Y → M₀}
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (hV : ∀ s, (U s : M₀) = ∑ y, (v s y).val)
    (X : M₀) :
    meanEnergy U X = globalDirichlet v X / D / N := by
  simp only [meanEnergy, HaltingLCS.CenterWalk.rootEnergy, hV, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ D), Fintype.expect_eq_sum_div_card,
    ← Finset.sum_div, globalDirichlet]

set_option maxHeartbeats 1400000 in
theorem localize_actual_mean (n r : J → ℕ)
    (T : CenterMaskedRankModel.Model n r ≃⋆ₐ[ℂ] M₀)
    {q : Y → M₀} (hq : Partition q)
    (hMem : ∀ y, q y ∈ rankAlgebra n r T)
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (U V : S → unitary M₀)
    (hV : ∀ s, (V s : M₀) = ∑ y, (v s y).val)
    (C β₁ β₂ : ℝ) (hC : 0 ≤ C)
    (hglobal₁ : ∀ X : M₀, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖X - ambient n r T X‖ ^ 2 / D ≤ C * meanEnergy U X + β₁)
    (hglobal₂ : ∀ X : M₀, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ambient n r T X = X → meanEnergy U X ≤ β₂) :
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧
      (∑ y, ((q y).trace.re / D) * ρ y) ≤ β₁ + β₂ + (C + 1) * editMeanCost U V ∧
      (∀ y, 0 < (q y).trace.re → ∀ X : LocalContraction (q y),
        ‖X.val - ambient n r T X.val‖ ^ 2 / (q y).trace.re ≤
          C * (𝔼 s, cutEnergy (q y) (v s y).val X.val) + ρ y) ∧
      ∀ y, 0 < (q y).trace.re → ∀ X : LocalContraction (q y),
        ambient n r T X.val = X.val → (𝔼 s, cutEnergy (q y) (v s y).val X.val) ≤ ρ y := by
  let E := ambient n r T
  let c := editMeanCost U V
  let b₁ := β₁ + C * c
  let b₂ := β₂ + c
  have hn : 0 < N := by positivity
  have hd : 0 < D := by positivity
  have hEr (y : Y) (X : M₀) (hX : X * q y = X) : E X * q y = E X := by
    dsimp [E]
    rw [← ambient_right_support n r T _ _ (hMem y), hX]
  -- Use the existing exact direct-sum and put both losses on the same
  -- scale by multiplying the near residual and slack by #S. Equivalently
  -- we can reuse the general one-sided suprema for the averaged functions.
  let A (y : Y) := LocalContraction (q y)
  let B (y : Y) := {X : A y // E X.val = X.val}
  let z (y : Y) : A y := LocalContraction.zero (q y) (hq.pos y)
  let zz (y : Y) : B y := ⟨z y, by change E 0 = 0; exact map_zero _⟩
  let : ∀ y, Nonempty (A y) := fun y => ⟨z y⟩
  let : ∀ y, Nonempty (B y) := fun y => ⟨zz y⟩
  let f (y : Y) (X : A y) := ‖X.val - E X.val‖ ^ 2 - C * (dirichlet v y X.val / N)
  let g (y : Y) (X : B y) := dirichlet v y X.val.val / N
  have hA (x : (y : Y) → A y) : (∑ y, f y (x y)) ≤ b₁ * D := by
    let X (y : Y) : M₀ := (x y).val
    obtain ⟨ha,hb⟩ := assembled_contraction hq X
      (fun y => (x y).2.1) (fun y => (x y).2.2.1)
      (fun y => (x y).2.2.2.1) (fun y => (x y).2.2.2.2)
    have hc := (abs_le.mp (energy_mean_change U V (∑ y, X y) ha hb)).2
    have hEdit : meanEnergy U (∑ y, X y) ≤ meanEnergy V (∑ y, X y) + c := by
      dsimp [c]
      linarith only [hc]
    have hh := (hglobal₁ _ ha hb).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hEdit hC) β₁)
    rw [edit_to_block_mean V v hV, globalDirichlet_eq hq v X
      (fun y => (x y).2.1) (fun y => (x y).2.2.1), map_sum, ← sum_sub_distrib] at hh
    rw [energy_sum hq _] at hh
    · have qle := (div_le_iff₀ hd).mp hh
      simp only [f, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      apply sub_le_iff_le_add.mpr
      convert qle using 1
      dsimp only [b₁]
      field_simp
      ring
    · intro y
      rw [Matrix.sub_mul, (show X y * q y = X y from (x y).2.2.1), hEr _ _ (x y).2.2.1]
  have hB (x : (y : Y) → B y) : (∑ y, g y (x y)) ≤ b₂ * D := by
    let X (y : Y) : M₀ := (x y).val.val
    obtain ⟨ha,hb⟩ := assembled_contraction hq X
      (fun y => (x y).val.2.1) (fun y => (x y).val.2.2.1)
      (fun y => (x y).val.2.2.2.1) (fun y => (x y).val.2.2.2.2)
    have hFix : E (∑ y, X y) = ∑ y, X y := by
      rw [map_sum]
      exact sum_congr rfl fun y _ => (x y).2
    have hc := (abs_le.mp (energy_mean_change U V (∑ y, X y) ha hb)).1
    have hh := hglobal₂ _ ha hb hFix
    have ht : meanEnergy V (∑ y, X y) ≤ b₂ := by
      dsimp [b₂,c]
      linarith only [hc,hh]
    rw [edit_to_block_mean V v hV, globalDirichlet_eq hq v X
      (fun y => (x y).val.2.1) (fun y => (x y).val.2.2.1), div_right_comm] at ht
    simpa only [g, Finset.sum_div] using (div_le_iff₀ hd).mp ht
  have hz (y : Y) : f y (z y) = 0 := by
    change ‖(0 : M₀) - E 0‖ ^ 2 - C * (dirichlet v y 0 / N) = 0
    simp [dirichlet]
  have hzz (y : Y) : g y (zz y) = 0 := by
    change dirichlet v y 0 / N = 0
    simp [dirichlet]
  obtain ⟨e, he, hsum, hnear, hrev⟩ := LocalizeSuprema.simultaneous_slack A B
    (fun _ => 1) (fun _ => by norm_num) f g
    (LocalizeSuprema.bounded_from_global A f z hz _ hA)
    (LocalizeSuprema.bounded_from_global B g zz hzz _ hB)
    (fun y => ⟨z y, (hz y).symm.le⟩) (fun y => ⟨zz y, (hzz y).symm.le⟩)
    (b₁ * D) (b₂ * D) (by simpa only [one_mul] using hA) (by simpa only [one_mul] using hB)
  have hMass (y : Y) : 0 ≤ (q y).trace.re :=
    (Complex.nonneg_iff.mp ((hq.pos y).trace_nonneg)).1
  have hExp (y : Y) (X : M₀) :
      (𝔼 s, cutEnergy (q y) (v s y).val X) =
        dirichlet v y X / N / (q y).trace.re := by
    simp only [cutEnergy, CornerLocalConjugation.comm, div_pow, Real.sq_sqrt (hMass y),
      Fintype.expect_eq_sum_div_card, ← Finset.sum_div, dirichlet]
    exact div_right_comm _ _ _
  refine ⟨fun y => e y / (q y).trace.re, fun y => div_nonneg (he y) (hMass y), ?_, ?_, ?_⟩
  · apply (NormalizedBlockGap.weighted_budget (n := I) _ _ hMass he).trans
    apply (div_le_iff₀ hd).mpr
    simp only [one_mul] at hsum
    convert hsum using 1
    dsimp [b₁,b₂,c]
    ring
  · intro y hy X
    have hh := sub_le_iff_le_add.mp (hnear y X)
    have hh' := div_le_div_of_nonneg_right hh hy.le
    rw [add_comm (e y), add_div, mul_div_assoc] at hh'
    simpa only [hExp] using hh'
  · intro y hy X hX
    rw [hExp]
    exact div_le_div_of_nonneg_right (hrev y (⟨X,hX⟩ : B y)) hy.le

end
end HaltingLCS.ActualSelectedBlock
