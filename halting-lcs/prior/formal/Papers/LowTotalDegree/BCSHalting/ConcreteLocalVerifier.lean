module

public import Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler

/-! Local branch probabilities after integrating out the unused neighbor
of the original question pair. The two branches share the same variable
names and equation format as the comparison branch. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler

open ThreeVariableVerifierCore QuantumParallelRepetition
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype X] [Fintype Y] {k n : ℕ}

noncomputable def drawMass (_a : Draw F n) : ℝ :=
  (Fintype.card (Draw F n) : ℝ)⁻¹

theorem drawMass_normalized (hn : 0 < n) : ∑ a : Draw F n, drawMass a = 1 := by
  let : Nonempty (Line F n) := line_nonempty hn
  have h : (Fintype.card (Draw F n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [drawMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

theorem drawMass_eq (a : Draw F n) :
    drawMass a = EndToEnd.lineLaw a.1.val *
      (Fintype.card (DistinctPair F) : ℝ)⁻¹ * (1 / 3 : ℝ) := by
  rw [drawMass, EndToEnd.lineLaw, ite_eq_left a.1.property, one_div]
  change (Fintype.card (Line F n × DistinctPair F × Fin 3) : ℝ)⁻¹ = _
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv_rev]
  have h : Fintype.card (Line F n) = (EndToEnd.lines (F := F) (m := n)).card :=
    Fintype.card_coe _
  rw [h, one_div]
  norm_num
  ring

abbrev LeftSample (D : AffineGameReuse.Data X Y k) :=
  Σ x : X, Draw F (D.width x + 1)

abbrev RightSample (Y F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :=
  Y × Draw F k

noncomputable def xMass (D : AffineGameReuse.Data X Y k) (x : X) : ℝ :=
  ∑ y, (D.weight x y : ℝ)

noncomputable def yMass (D : AffineGameReuse.Data X Y k) (y : Y) : ℝ :=
  ∑ x, (D.weight x y : ℝ)

theorem xMass_normalized (D : AffineGameReuse.Data X Y k) : ∑ x, xMass D x = 1 := by
  unfold xMass
  exact_mod_cast D.normalized

theorem yMass_normalized (D : AffineGameReuse.Data X Y k) : ∑ y, yMass D y = 1 := by
  unfold yMass
  rw [Finset.sum_comm]
  exact xMass_normalized D

theorem xMass_nonneg (D : AffineGameReuse.Data X Y k) (x : X) : 0 ≤ xMass D x :=
  Finset.sum_nonneg fun y _ => by exact_mod_cast D.nonnegative x y

theorem yMass_nonneg (D : AffineGameReuse.Data X Y k) (y : Y) : 0 ≤ yMass D y :=
  Finset.sum_nonneg fun x _ => by exact_mod_cast D.nonnegative x y

/-- In the local-x branch, the original y is never sent or otherwise used. -/
noncomputable def leftSampler [CharP F 2] (D : AffineGameReuse.Data X Y k) :
    Sampler (LeftSample (F := F) D) (Variable (F := F) D) where
  mass a := xMass D a.1 * drawMass a.2
  nonneg a := mul_nonneg (xMass_nonneg D a.1) (by unfold drawMass; positivity)
  normalized := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, drawMass_normalized (Nat.zero_lt_succ _), mul_one,
      xMass_normalized]
  row a := equation a.2.1 a.2.2.1 (leftAddress D a.1 a.2.1.val)
  slot a := a.2.2.2
  distinct a := equation_injective _ _ (leftAddress_injective D a.1 a.2.1.val)

/-- In the local-y branch, the original x is never sent or otherwise used. -/
noncomputable def rightSampler [CharP F 2] (D : AffineGameReuse.Data X Y k) (hk : 0 < k) :
    Sampler (RightSample Y F k) (Variable (F := F) D) where
  mass a := yMass D a.1 * drawMass a.2
  nonneg a := mul_nonneg (yMass_nonneg D a.1) (by unfold drawMass; positivity)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, drawMass_normalized hk, mul_one, yMass_normalized]
  row a := equation a.2.1 a.2.2.1 (rightAddress D a.1 a.2.1.val)
  slot a := a.2.2.2
  distinct a := equation_injective _ _ (rightAddress_injective D a.1 a.2.1.val)

end Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
