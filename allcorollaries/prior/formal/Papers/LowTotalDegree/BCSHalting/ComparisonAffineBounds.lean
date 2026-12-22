module

public import Papers.LowTotalDegree.BCSHalting.ComparisonMaskOperators

/-! Padded affine specialization of all three comparison operator bounds. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix Finset TraceCharacter QuantumParallelRepetition
open scoped Kronecker ComplexOrder MatrixOrder

variable {F n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Fintype n] [Fintype m]

open Classical in
/-- Applied to the padded affine system, the three comparison moments are
bounded by the binary game's entangled value, for every nonzero trace index. -/
theorem three_affine_row_bounds {X Y : Type} [Fintype X] [Fintype Y] {k b : ℕ}
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (ρ : DensityMatrix (n × m)) {r : F} (hr : r ≠ 0)
    (A₀ A₁ : X → (Fin b → F) → Matrix n n ℂ) (A₂ : Y → (Fin k → F) → Matrix n n ℂ)
    (X₀ X₁ : X → (Fin b → F) → Matrix m m ℂ) (X₂ : Y → (Fin k → F) → Matrix m m ℂ)
    (hA₀ : ∀ x i, star (A₀ x i) * A₀ x i ≤ 1)
    (hA₁ : ∀ x i, star (A₁ x i) * A₁ x i ≤ 1)
    (hA₂ : ∀ y i, star (A₂ y i) * A₂ y i ≤ 1)
    (hX₀ : ∀ x i, star (X₀ x i) * X₀ x i ≤ 1)
    (hX₁ : ∀ x i, star (X₁ x i) * X₁ x i ≤ 1)
    (hX₂ : ∀ y i, star (X₂ y i) * X₂ y i ≤ 1)
    (hh₀ : ∀ x i, (X₀ x i).IsHermitian) (hh₁ : ∀ x i, (X₁ x i).IsHermitian) :
    let L (x : X) (y : Y) := AffineGameReuse.paddedLinear (b := b) D x y
    let c (x : X) (y : Y) := r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
    let τ := √(entangledValue (AffineGameReuse.asGame D hb))
    (|∑ x, ∑ y, (D.weight x y : ℝ) * expect ρ
      (rowAverage (L x y) (c x y) fun h j s => A₀ x h ⊗ₖ (X₁ x j * X₂ y s))| ≤ τ) ∧
    (|∑ x, ∑ y, (D.weight x y : ℝ) * expect ρ
      (rowAverage (L x y) (c x y) fun h j s => A₁ x j ⊗ₖ (X₀ x h * X₂ y s))| ≤ τ) ∧
    (|∑ x, ∑ y, (D.weight x y : ℝ) * expect ρ
      (rowAverage (L x y) (c x y) fun h j s => A₂ y s ⊗ₖ (X₀ x h * X₁ x j))| ≤ τ) := by
  dsimp only
  let fa₀ : Fintype (Fin b → F) := inferInstance
  let fb₀ : Fintype (Fin k → F) := inferInstance
  let G : @Game X Y (Fin b → F) (Fin k → F) _ _ fa₀ fb₀ :=
    AffineGameReuse.extendedGame D hb r
  let L : X → Y → Matrix (Fin k) (Fin b) F := AffineGameReuse.paddedLinear D
  let c : X → Y → Fin k → F := fun x y =>
    r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
  let fa := @Pi.instFintype (Fin b) (fun _ => F)
    (fun i j => Classical.propDecidable (i = j)) _ _
  let fb := @Pi.instFintype (Fin k) (fun _ => F)
    (fun i j => Classical.propDecidable (i = j)) _ _
  let G' : @Game X Y (Fin b → F) (Fin k → F) _ _ fa fb :=
    { questionWeight := fun x y => D.weight x y
      weight_nonneg := (AffineGameReuse.asGame D hb).weight_nonneg
      weight_normalized := (AffineGameReuse.asGame D hb).weight_normalized
      predicate := @Game.predicate X Y (Fin b → F) (Fin k → F) _ _ fa₀ fb₀ G }
  have hgraph (x y a o) :
      @Game.predicate X Y (Fin b → F) (Fin k → F) _ _ fa fb G' x y a o = true ↔
        o = (L x y).mulVec a + c x y :=
    AffineGameReuse.extendedGame_predicate_graph D hb r x y a o
  have h := three_real_row_bounds (F := F) (I := Fin b) (J := Fin k) (n := n) (m := m)
    G' ρ L c hgraph A₀ A₁ A₂ X₀ X₁ X₂ hA₀ hA₁ hA₂ hX₀ hX₁ hX₂ hh₀ hh₁
  have htransport : @entangledValue X Y (Fin b → F) (Fin k → F) _ _ fa fb G' ≤
      @entangledValue X Y (Fin b → F) (Fin k → F) _ _ fa₀ fb₀ G :=
    @OutcomeLegalize.value_le X Y (Fin b → F) (Fin b → F) (Fin k → F) (Fin k → F)
      _ _ fa fa₀ fb fb₀ G' G (fun _ a => a) (fun _ o => o) rfl
      (fun _ _ _ _ _ hp => hp)
  have hτ : √(@entangledValue X Y (Fin b → F) (Fin k → F) _ _ fa fb G') ≤
      √(entangledValue (AffineGameReuse.asGame D hb)) :=
    Real.sqrt_le_sqrt (htransport.trans (AffineGameReuse.extendedGame_value_le D hb hr))
  have hweight (x y) : @Game.questionWeight X Y (Fin b → F) (Fin k → F) _ _ fa fb G' x y =
      (D.weight x y : ℝ) := rfl
  exact ⟨(by simpa only [hweight, L, c] using h.1.trans hτ),
    (by simpa only [hweight, L, c] using h.2.1.trans hτ),
    (by simpa only [hweight, L, c] using h.2.2.trans hτ)⟩

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
