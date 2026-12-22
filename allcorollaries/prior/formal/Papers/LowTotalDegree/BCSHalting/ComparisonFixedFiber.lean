module

public import Papers.LowTotalDegree.BCSHalting.ComparisonReflectionAssembly

/-! The sharp comparison inequalities on each nonzero verifier fiber. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition ComparisonRowSampling TraceCharacter
open scoped BigOperators Kronecker ComplexOrder MatrixOrder InnerProductSpace

variable {F X Y n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] [Fintype n] [Fintype m] {b k : ℕ}

open Classical in
theorem fixed_fiber_comparison
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (ρ : DensityMatrix (n × m)) {r : F} (hr : r ≠ 0)
    (A : PositionedRow X Y F b k → Matrix n n ℂ)
    (B : Key X Y F b k → Matrix m m ℂ)
    (hA : ∀ a, (A a).IsHermitian) (hB : ∀ j, (B j).IsHermitian)
    (ha : ∀ a, A a * A a = 1) (hb₂ : ∀ j, B j * B j = 1)
    (hc₀₁ : ∀ a, Commute (A (0, a)) (A (1, a)))
    (hc₀₂ : ∀ a, Commute (A (0, a)) (A (2, a)))
    (hc₁₂ : ∀ a, Commute (A (1, a)) (A (2, a)))
    (hpar : ∀ a : Row X Y F b k, A (0, a) * A (1, a) * A (2, a) =
      vectorSign (r • (fun i => algebraMap (ZMod 2) F (D.offset a.1.1 a.1.2 i))) a.2.2 • 1) :
    let L : X → Y → Matrix (Fin k) (Fin b) F := AffineGameReuse.paddedLinear (b := b) D
    let τ := √(entangledValue (AffineGameReuse.asGame D hb))
    let u := ∑ a, weight (fun x y => (D.weight x y : ℝ)) a *
      expect ρ (A a ⊗ₖ B (name L a.2 a.1))
    1 - τ ≤ (10 + 4 * Real.sqrt 3) * ((1 - u) / 2) ∧
      2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ := by
  dsimp only
  let L : X → Y → Matrix (Fin k) (Fin b) F := AffineGameReuse.paddedLinear (b := b) D
  let c (x : X) (y : Y) : Fin k → F := r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
  let p (x : X) (y : Y) := (D.weight x y : ℝ)
  let key (a : PositionedRow X Y F b k) := name L a.2 a.1
  let Z₀ (x : X) (h : Fin b → F) := B (.inl (x, h))
  let Z₁ (x : X) (h : Fin b → F) := B (.inr (.inl (x, h)))
  let Z₂ (y : Y) (s : Fin k → F) := B (.inr (.inr (y, s)))
  let Q := sampledQ L c Z₀ Z₁ Z₂
  let τ := √(entangledValue (AffineGameReuse.asGame D hb))
  have hp (x : X) (y : Y) : 0 ≤ p x y := by dsimp only [p]; exact_mod_cast D.nonnegative x y
  have hp₁ : ∑ x, ∑ y, p x y = 1 := by dsimp only [p]; exact_mod_cast D.normalized
  have hBc (j) : star (B j) * B j ≤ 1 := by
    change (B j)ᴴ * B j ≤ 1
    rw [(hB j).eq, hb₂]
  have hτ := abs_conditional_state_pair_le D hb ρ hr A hA
    (fun a => (reflection_bounds _ (hA a) (ha a)).1)
    (fun a => (reflection_bounds _ (hA a) (ha a)).2)
    Z₀ Z₁ Z₂ (fun _ _ => hBc _) (fun _ _ => hBc _) (fun _ _ => hBc _)
    (fun _ _ => hB _) (fun _ _ => hB _) (fun _ _ => hB _)
  have hQ (a) : (Q a).IsHermitian := by
    rcases a with ⟨i, ⟨x, y⟩, h, s⟩
    dsimp only [Q, sampledQ, byPosition, Z₀, Z₁, Z₂]
    split_ifs <;>
      exact (symProduct_hermitian (hB _) (hB _)).smul (by exact star_trivial _)
  have hs := comparison_of_paired_reflections ρ (unpositionedWeight p)
    (fun a => mul_nonneg (by norm_num) (weight_nonneg p hp (0, a)))
    (unpositionedWeight_normalized p hp₁) key A B Q hA hB hQ ha hb₂ τ
  have he : positionWeight (unpositionedWeight (F := F) (b := b) (k := k) p) =
      ComparisonRowSampling.weight p := funext (positionWeight_unpositioned p)
  rw [he] at hs
  apply hs ((le_abs_self _).trans hτ)
  rintro ⟨i, a⟩
  rcases a with ⟨⟨x, y⟩, h, s⟩
  let a : Row X Y F b k := ((x, y), h, s)
  let j := h + (L x y).transpose.mulVec s
  have hfac := three_parity_factors (A (0, a)) (A (1, a)) (A (2, a)) (Z₀ x h) (Z₁ x j) (Z₂ y s)
    (vectorSign (c x y) s) (ha _) (ha _) (ha _) (hc₀₁ a) (hc₀₂ a) (hc₁₂ a) (hpar a)
  have hs₀ := kronecker_reflection_square (A (0, a)) (Z₀ x h) (ha _) (hb₂ _)
  have hs₁ := kronecker_reflection_square (A (1, a)) (Z₁ x j) (ha _) (hb₂ _)
  have hs₂ := kronecker_reflection_square (A (2, a)) (Z₂ y s) (ha _) (hb₂ _)
  fin_cases i
  · change quadratic (halfPair (A (1, a) ⊗ₖ Z₁ x j) (A (2, a) ⊗ₖ Z₂ y s)) = _
    rw [quadratic_halfPair _ _ hs₁ hs₂, hfac.1]
    rfl
  · change quadratic (halfPair (A (0, a) ⊗ₖ Z₀ x h) (A (2, a) ⊗ₖ Z₂ y s)) = _
    rw [quadratic_halfPair _ _ hs₀ hs₂, hfac.2.1]
    rfl
  · change quadratic (halfPair (A (0, a) ⊗ₖ Z₀ x h) (A (1, a) ⊗ₖ Z₁ x j)) = _
    rw [quadratic_halfPair _ _ hs₀ hs₁, hfac.2.2]
    rfl

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
