module

public import Papers.LowTotalDegree.BCSHalting.ComparisonSampleMoments

/-! Identify the affine Fourier moment with the weighted conditional projection. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition TraceCharacter
open ComparisonRowSampling FiniteConditionalProjection
open scoped Kronecker ComplexOrder MatrixOrder InnerProductSpace

variable {F X Y n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] [Fintype n] [Fintype m] {b k : ℕ}

abbrev PositionedRow (X Y F : Type) (b k : ℕ) := Fin 3 × Row X Y F b k

/-- Bob's phase-weighted product of the two observables at the other positions. -/
noncomputable def sampledQ
    (L : X → Y → Matrix (Fin k) (Fin b) F) (c : X → Y → Fin k → F)
    (Z₀ Z₁ : X → (Fin b → F) → Matrix m m ℂ) (Z₂ : Y → (Fin k → F) → Matrix m m ℂ)
    (a : PositionedRow X Y F b k) : Matrix m m ℂ :=
  let (i, (x, y), h, s) := a
  let j := h + (L x y).transpose.mulVec s
  vectorSign (c x y) s • byPosition
    (symProduct (Z₁ x j) (Z₂ y s))
    (symProduct (Z₀ x h) (Z₂ y s))
    (symProduct (Z₀ x h) (Z₁ x j)) i

omit [Fintype F] [Fintype X] [Fintype Y] in
theorem expect_sampledQ (ρ : DensityMatrix (n × m))
    (L : X → Y → Matrix (Fin k) (Fin b) F) (c : X → Y → Fin k → F)
    (A : Key X Y F b k → Matrix n n ℂ)
    (Z₀ Z₁ : X → (Fin b → F) → Matrix m m ℂ) (Z₂ : Y → (Fin k → F) → Matrix m m ℂ)
    (a : PositionedRow X Y F b k) :
    expect ρ (A (name L a.2 a.1) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a) =
      symmetricSamplePair ρ L c (fun x h => A (.inl (x, h)))
        (fun x j => A (.inr (.inl (x, j)))) (fun y s => A (.inr (.inr (y, s)))) Z₀ Z₁ Z₂ a := by
  rcases a with ⟨i, ⟨x, y⟩, h, s⟩
  simp only [name, sampledQ, symmetricSamplePair, Matrix.kronecker_smul, expect_smul_real,
    byPosition]
  split_ifs <;> rfl

open Classical in
/-- The exact conditional projection pairing required by the comparison proof.
Conditioning uses the true joint row law, including zero-weight fibers. -/
theorem abs_conditional_state_pair_le
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (ρ : DensityMatrix (n × m)) {r : F} (hr : r ≠ 0)
    (Yobs : PositionedRow X Y F b k → Matrix n n ℂ)
    (hY : ∀ a, (Yobs a).IsHermitian)
    (hlo : ∀ a, -1 ≤ Yobs a) (hhi : ∀ a, Yobs a ≤ 1)
    (Z₀ Z₁ : X → (Fin b → F) → Matrix m m ℂ) (Z₂ : Y → (Fin k → F) → Matrix m m ℂ)
    (hZ₀ : ∀ x i, star (Z₀ x i) * Z₀ x i ≤ 1)
    (hZ₁ : ∀ x i, star (Z₁ x i) * Z₁ x i ≤ 1)
    (hZ₂ : ∀ y i, star (Z₂ y i) * Z₂ y i ≤ 1)
    (hz₀ : ∀ x i, (Z₀ x i).IsHermitian) (hz₁ : ∀ x i, (Z₁ x i).IsHermitian)
    (hz₂ : ∀ y i, (Z₂ y i).IsHermitian) :
    let L (x : X) (y : Y) := AffineGameReuse.paddedLinear (b := b) D x y
    let c (x : X) (y : Y) := r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
    let p := weight (F := F) (b := b) (k := k) (fun x y => (D.weight x y : ℝ))
    let key := fun (a : PositionedRow X Y F b k) => name L a.2 a.1
    let U := fun a => stateVector ρ (Yobs a ⊗ₖ (1 : Matrix m m ℂ))
    let W := fun a => stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a)
    |∑ a, p a * ⟪mean p key U (key a), W a⟫_ℝ| ≤
      √(entangledValue (AffineGameReuse.asGame D hb)) := by
  dsimp only
  let L : X → Y → Matrix (Fin k) (Fin b) F := AffineGameReuse.paddedLinear D
  let c : X → Y → Fin k → F := fun x y =>
    r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
  let p := weight (F := F) (b := b) (k := k) (fun x y => (D.weight x y : ℝ))
  let key (a : PositionedRow X Y F b k) := name L a.2 a.1
  have hp : ∀ a, 0 ≤ p a := weight_nonneg _ (fun x y => by exact_mod_cast D.nonnegative x y)
  let A := matrixMean p key Yobs
  have hA (j) : (A j).IsHermitian := (matrixMean_bounds p hp key Yobs hY hlo hhi j).1
  have hc (j) : star (A j) * A j ≤ 1 := matrixMean_contraction p hp key Yobs hY hlo hhi j
  have he (a : PositionedRow X Y F b k) :
      ⟪mean p key (fun i => stateVector ρ (Yobs i ⊗ₖ (1 : Matrix m m ℂ))) (key a),
        stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a)⟫_ℝ =
        expect ρ (A (key a) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a) := by
    rw [stateVector_mean_left, stateVector_inner]
    change expect ρ ((A (key a) ⊗ₖ (1 : Matrix m m ℂ))ᴴ *
      ((1 : Matrix n n ℂ) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a)) = _
    rw [Matrix.conjTranspose_kronecker, (hA _).eq, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change |∑ a, p a *
    ⟪mean p key (fun i => stateVector ρ (Yobs i ⊗ₖ (1 : Matrix m m ℂ))) (key a),
      stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a)⟫_ℝ| ≤ _
  simp_rw [he]
  change |∑ a, p a * expect ρ (A (name L a.2 a.1) ⊗ₖ sampledQ L c Z₀ Z₁ Z₂ a)| ≤ _
  simp_rw [expect_sampledQ]
  exact abs_symmetricSamplePair_le D hb ρ hr _ _ _ Z₀ Z₁ Z₂
    (fun _ _ => hc _) (fun _ _ => hc _) (fun _ _ => hc _) hZ₀ hZ₁ hZ₂
    (fun _ _ => hA _) (fun _ _ => hA _) (fun _ _ => hA _) hz₀ hz₁ hz₂

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
