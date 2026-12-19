module

public import Papers.LowTotalDegree.BCSHalting.ComparisonAffineBounds
public import Papers.LowTotalDegree.BCSHalting.ComparisonRowSampling
public import Papers.LowTotalDegree.BCSHalting.ComparisonRowMoments

/-! Identify the real affine Fourier pairings with moments under the joint row law. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix Finset QuantumParallelRepetition TraceCharacter
open scoped Kronecker ComplexOrder MatrixOrder

variable {N : Type} [Fintype N]

theorem expect_sum {I : Type} (s : Finset I) (ρ : DensityMatrix N)
    (A : I → Matrix N N ℂ) :
    expect ρ (∑ i ∈ s, A i) = ∑ i ∈ s, expect ρ (A i) := by
  simp only [expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem expect_smul_real (ρ : DensityMatrix N) (t : ℝ) (A : Matrix N N ℂ) :
    expect ρ (t • A) = t * expect ρ A := by
  simp [expect, Matrix.mul_smul, Matrix.trace_smul]


/-- Symmetrization leaves the real mixed-state moment unchanged. -/
theorem expect_symProduct {n m : Type} [Fintype n] [Fintype m]
    (R : DensityMatrix (n × m)) (A : Matrix n n ℂ) (B C : Matrix m m ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    expect R (A ⊗ₖ symProduct B C) = expect R (A ⊗ₖ (B * C)) := by
  have hrev : expect R (A ⊗ₖ (C * B)) = expect R (A ⊗ₖ (B * C)) := by
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
      hA.eq, hB.eq, hC.eq] using expect_adjoint R (A ⊗ₖ (B * C))
  rw [symProduct, Matrix.kronecker_smul, Matrix.kronecker_add, expect_smul_real, expect_add, hrev]
  ring

variable {F I J : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Fintype I] [Fintype J]

open Classical in
theorem expect_rowAverage {n m : Type} [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) (L : Matrix J I F) (c : J → F)
    (U : (I → F) → (I → F) → (J → F) → Matrix (n × m) (n × m) ℂ) :
    expect ρ (rowAverage L c U) =
      (Fintype.card (J → F) : ℝ)⁻¹ * ∑ s, vectorSign c s *
        ((Fintype.card (I → F) : ℝ)⁻¹ * ∑ h, expect ρ (U h (h + L.transpose.mulVec s) s)) := by
  simp only [rowAverage, expect_smul_real, expect_sum]

variable {X Y : Type} [Fintype X] [Fintype Y] {b k : ℕ}

theorem expect_rowAverage_fin {n m : Type} [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) (L : Matrix (Fin k) (Fin b) F) (c : Fin k → F)
    (U : (Fin b → F) → (Fin b → F) → (Fin k → F) → Matrix (n × m) (n × m) ℂ) :
    expect ρ (rowAverage L c U) =
      (Fintype.card (Fin k → F) : ℝ)⁻¹ * ∑ s, vectorSign c s *
        ((Fintype.card (Fin b → F) : ℝ)⁻¹ * ∑ h, expect ρ (U h (h + L.transpose.mulVec s) s)) := by
  convert! expect_rowAverage ρ L c U using 8


def byPosition {T : Type} (a b c : T) (i : Fin 3) : T :=
  if i = 0 then a else if i = 1 then b else c

/-- Average the three positional moments using exactly the manuscript's law. -/
theorem sum_comparison_moments {n m : Type} [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) (p : X → Y → ℝ)
    (L : X → Y → Matrix (Fin k) (Fin b) F) (c : X → Y → Fin k → F)
    (U₀ U₁ U₂ : X → Y → (Fin b → F) → (Fin b → F) → (Fin k → F) →
      Matrix (n × m) (n × m) ℂ) :
    (∑ a : Fin 3 × ComparisonRowSampling.Row X Y F b k,
      ComparisonRowSampling.weight p a *
        (vectorSign (c a.2.1.1 a.2.1.2) a.2.2.2 *
          expect ρ (byPosition U₀ U₁ U₂ a.1 a.2.1.1 a.2.1.2 a.2.2.1
            (a.2.2.1 + (L a.2.1.1 a.2.1.2).transpose.mulVec a.2.2.2) a.2.2.2))) =
      (1 / 3 : ℝ) * ((∑ x, ∑ y, p x y * expect ρ (rowAverage (L x y) (c x y) (U₀ x y))) +
        (∑ x, ∑ y, p x y * expect ρ (rowAverage (L x y) (c x y) (U₁ x y))) +
        (∑ x, ∑ y, p x y * expect ρ (rowAverage (L x y) (c x y) (U₂ x y)))) := by
  rw [ComparisonRowSampling.sum_weight]
  simp only [Fin.sum_univ_three, expect_rowAverage_fin, byPosition]
  norm_num [Finset.mul_sum, mul_assoc, mul_left_comm]

variable {n m : Type} [Fintype n] [Fintype m]

/-- Real pairing of the conditional Alice observable with the symmetrized
product of the two remaining Bob observables, including the row phase. -/
noncomputable def symmetricSamplePair (ρ : DensityMatrix (n × m))
    (L : X → Y → Matrix (Fin k) (Fin b) F) (c : X → Y → Fin k → F)
    (A₀ A₁ : X → (Fin b → F) → Matrix n n ℂ) (A₂ : Y → (Fin k → F) → Matrix n n ℂ)
    (Z₀ Z₁ : X → (Fin b → F) → Matrix m m ℂ) (Z₂ : Y → (Fin k → F) → Matrix m m ℂ)
    (a : Fin 3 × ComparisonRowSampling.Row X Y F b k) : ℝ :=
  let (i, (x, y), h, s) := a
  let j := h + (L x y).transpose.mulVec s
  vectorSign (c x y) s * expect ρ (byPosition
    (A₀ x h ⊗ₖ symProduct (Z₁ x j) (Z₂ y s))
    (A₁ x j ⊗ₖ symProduct (Z₀ x h) (Z₂ y s))
    (A₂ y s ⊗ₖ symProduct (Z₀ x h) (Z₁ x j)) i)

open Classical in
/-- The symmetrized moment in the actual sampling law has the manuscript's
bound, for any Hermitian conditional Alice contractions. -/
theorem abs_symmetricSamplePair_le
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (ρ : DensityMatrix (n × m)) {r : F} (hr : r ≠ 0)
    (A₀ A₁ : X → (Fin b → F) → Matrix n n ℂ) (A₂ : Y → (Fin k → F) → Matrix n n ℂ)
    (Z₀ Z₁ : X → (Fin b → F) → Matrix m m ℂ) (Z₂ : Y → (Fin k → F) → Matrix m m ℂ)
    (hA₀ : ∀ x i, star (A₀ x i) * A₀ x i ≤ 1)
    (hA₁ : ∀ x i, star (A₁ x i) * A₁ x i ≤ 1)
    (hA₂ : ∀ y i, star (A₂ y i) * A₂ y i ≤ 1)
    (hZ₀ : ∀ x i, star (Z₀ x i) * Z₀ x i ≤ 1)
    (hZ₁ : ∀ x i, star (Z₁ x i) * Z₁ x i ≤ 1)
    (hZ₂ : ∀ y i, star (Z₂ y i) * Z₂ y i ≤ 1)
    (ha₀ : ∀ x i, (A₀ x i).IsHermitian) (ha₁ : ∀ x i, (A₁ x i).IsHermitian)
    (ha₂ : ∀ y i, (A₂ y i).IsHermitian)
    (hz₀ : ∀ x i, (Z₀ x i).IsHermitian) (hz₁ : ∀ x i, (Z₁ x i).IsHermitian)
    (hz₂ : ∀ y i, (Z₂ y i).IsHermitian) :
    let L (x : X) (y : Y) := AffineGameReuse.paddedLinear (b := b) D x y
    let c (x : X) (y : Y) := r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
    |∑ a, ComparisonRowSampling.weight (fun x y => (D.weight x y : ℝ)) a *
      symmetricSamplePair ρ L c A₀ A₁ A₂ Z₀ Z₁ Z₂ a| ≤
      √(entangledValue (AffineGameReuse.asGame D hb)) := by
  let L : X → Y → Matrix (Fin k) (Fin b) F := AffineGameReuse.paddedLinear D
  let c : X → Y → Fin k → F := fun x y =>
    r • (fun i => algebraMap (ZMod 2) F (D.offset x y i))
  let U₀ := fun x y h j s => A₀ x h ⊗ₖ (Z₁ x j * Z₂ y s)
  let U₁ := fun x y h j s => A₁ x j ⊗ₖ (Z₀ x h * Z₂ y s)
  let U₂ := fun x y h j s => A₂ y s ⊗ₖ (Z₀ x h * Z₁ x j)
  have hs (a : Fin 3 × ComparisonRowSampling.Row X Y F b k) :
      symmetricSamplePair ρ L c A₀ A₁ A₂ Z₀ Z₁ Z₂ a =
        vectorSign (c a.2.1.1 a.2.1.2) a.2.2.2 *
          expect ρ (byPosition U₀ U₁ U₂ a.1 a.2.1.1 a.2.1.2 a.2.2.1
            (a.2.2.1 + (L a.2.1.1 a.2.1.2).transpose.mulVec a.2.2.2) a.2.2.2) := by
    rcases a with ⟨i, ⟨x, y⟩, h, s⟩
    simp only [symmetricSamplePair, byPosition, U₀, U₁, U₂]
    split_ifs <;> rw [expect_symProduct ρ _ _ _ (by first | apply ha₀ | apply ha₁ | apply ha₂)
      (by first | apply hz₀ | apply hz₁) (by first | apply hz₁ | apply hz₂)]
  change |∑ a, _ * symmetricSamplePair ρ L c A₀ A₁ A₂ Z₀ Z₁ Z₂ a| ≤ _
  simp_rw [hs]
  rw [sum_comparison_moments]
  obtain ⟨h₀, h₁, h₂⟩ :=
    three_affine_row_bounds D hb ρ hr A₀ A₁ A₂ Z₀ Z₁ Z₂ hA₀ hA₁ hA₂ hZ₀ hZ₁ hZ₂ hz₀ hz₁
  dsimp only [L, c, U₀, U₁, U₂]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₀).1, (abs_le.mp h₁).1, (abs_le.mp h₂).1],
    by linarith [(abs_le.mp h₀).2, (abs_le.mp h₁).2, (abs_le.mp h₂).2]⟩

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
