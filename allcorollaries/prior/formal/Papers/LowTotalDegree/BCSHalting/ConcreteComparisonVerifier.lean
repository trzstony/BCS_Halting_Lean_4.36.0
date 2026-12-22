module

public import Papers.LowTotalDegree.BCSHalting.ComparisonFiberGame
public import Papers.LowTotalDegree.BCSHalting.ComparisonAveraging
public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
public import Papers.LowTotalDegree.BCSHalting.UniformMaskPrefix

/-! The comparison sampler in Section 9 sends exactly the three-variable
equation and one untagged variable. The proof's position tags and padding
are not part of either player's questions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier

open QuantumParallelRepetition ComparisonRowSampling ComparisonOperatorCauchy
open ThreeVariableVerifierCore
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {b k : ℕ}

abbrev Outer (F : Type) [Zero F] := TraceIndex F × F

abbrev Sample (X Y F : Type) [Zero F] (b k : ℕ) :=
  Outer F × PositionedRow X Y F b k

/-- A variable named by Bob's actual question, with no position tag. -/
def sendVar (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (o : Outer F) :
    Key X Y F b k → Variable (F := F) D
  | .inl (x, h) => left D x (UniformMaskPrefix.restrict (hb x) h) o.2 o.1
  | .inr (.inl (x, h)) => left D x (UniformMaskPrefix.restrict (hb x) h) (o.2 + 1) o.1
  | .inr (.inr (y, s)) => right D y s o.1

noncomputable def sendRow (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (o : Outer F) (w : Row X Y F b k) : Equation (Variable (F := F) D) :=
  (fun i => sendVar D hb o (name (AffineGameReuse.paddedLinear D) w i),
    ComparisonFiberGame.rhs D o.1.val w)

omit [Fintype F] [DecidableEq F] in
theorem sendRow_injective (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (o : Outer F) (w : Row X Y F b k) : Function.Injective (sendRow D hb o w).1 := by
  rcases w with ⟨⟨x, y⟩, h, s⟩
  intro i j hij
  have hne : o.2 ≠ o.2 + 1 := by
    intro he
    have he' : o.2 + 0 = o.2 + 1 := by simpa only [add_zero] using he
    exact zero_ne_one (add_left_cancel he')
  have hne' := hne.symm
  fin_cases i <;> fin_cases j <;>
    simp [sendRow, name, sendVar, left, right, hne, hne'] at hij ⊢

/-- Extension of the actual, unpadded linear matrix to the field. -/
def originalLinear (D : AffineGameReuse.Data X Y k) (x : X) (y : Y) :
    Matrix (Fin k) (Fin (D.width x)) F :=
  fun i j => algebraMap (ZMod 2) F (D.linear x y i j)

omit [Fintype F] [DecidableEq F] in
theorem restrict_shift (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (x : X) (y : Y) (h : Fin b → F) (s : Fin k → F) :
    UniformMaskPrefix.restrict (hb x)
      (h + (AffineGameReuse.paddedLinear D x y).transpose.mulVec s) =
      UniformMaskPrefix.restrict (hb x) h + (originalLinear D x y).transpose.mulVec s := by
  funext i
  simp [UniformMaskPrefix.restrict, Matrix.mulVec, dotProduct, AffineGameReuse.paddedLinear,
    originalLinear, i.isLt]

/-- The actual equation in the original mask dimensions, prior to choosing
which of its three variables is sent to Bob. -/
noncomputable def actualRow (D : AffineGameReuse.Data X Y k) (o : Outer F)
    (x : X) (y : Y) (h : Fin (D.width x) → F) (s : Fin k → F) :
    Equation (Variable (F := F) D) :=
  (fun i =>
    if i = 0 then left D x h o.2 o.1
    else if i = 1 then left D x (h + (originalLinear D x y).transpose.mulVec s) (o.2 + 1) o.1
    else right D y s o.1,
  comparisonRhs (o.1.val • (fun i => algebraMap (ZMod 2) F (D.offset x y i))) s)

omit [Fintype F] [DecidableEq F] in
theorem sendRow_eq_actualRow (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (o : Outer F) (x : X) (y : Y) (h : Fin b → F) (s : Fin k → F) :
    sendRow D hb o ((x, y), h, s) = actualRow D o x y (UniformMaskPrefix.restrict (hb x) h) s := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [sendRow, actualRow, name, sendVar, restrict_shift]

noncomputable def outerMass (_o : Outer F) : ℝ :=
  (Fintype.card (TraceIndex F) : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹

omit [Algebra (ZMod 2) F] in
theorem outerMass_normalized : ∑ o : Outer F, outerMass o = 1 := by
  let : Nonempty (TraceIndex F) := ⟨⟨1, one_ne_zero⟩⟩
  have hr : (Fintype.card (TraceIndex F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [outerMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card (TraceIndex F × F) : ℝ) * _ = _
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp

noncomputable def mass (D : AffineGameReuse.Data X Y k) (a : Sample X Y F b k) : ℝ :=
  outerMass a.1 * ComparisonFiberGame.mass D a.2

omit [Algebra (ZMod 2) F] in
theorem mass_nonneg (D : AffineGameReuse.Data X Y k) (a : Sample X Y F b k) :
    0 ≤ mass D a :=
  mul_nonneg (by unfold outerMass; positivity)
    (weight_nonneg (fun x y => (D.weight x y : ℝ))
      (fun x y => by exact_mod_cast D.nonnegative x y) a.2)

omit [Algebra (ZMod 2) F] in
theorem mass_normalized (D : AffineGameReuse.Data X Y k) :
    ∑ a : Sample X Y F b k, mass D a = 1 := by
  have h₁ := weight_normalized (F := F) (b := b) (k := k)
    (fun x y => (D.weight x y : ℝ)) (by exact_mod_cast D.normalized)
  simp only [Fintype.sum_prod_type, mass, ← Finset.mul_sum, ComparisonFiberGame.mass, h₁, mul_one]
  simp only [← Fintype.sum_prod_type, outerMass_normalized]

/-- The pushed-forward questions are a concrete realization of the
comparison branch. Uniform padding stays private to the sampler. -/
noncomputable def sampler (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    Sampler (Sample X Y F b k) (Variable (F := F) D) where
  mass := mass D
  nonneg := mass_nonneg D
  normalized := mass_normalized D
  row a := sendRow D hb a.1 a.2.2
  slot a := a.2.1
  distinct a := sendRow_injective D hb a.1 a.2.2

/-- For every integrand on the public questions the sampler is exactly the
paper's independent uniform sampling of the original masks, trace index,
spare coordinate and slot, with the original law on question pairs. -/
theorem sampler_exact (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (f : Equation (Variable (F := F) D) → Variable (F := F) D → ℝ) :
    (∑ a, (sampler D hb).mass a * f ((sampler D hb).row a)
      (((sampler D hb).row a).1 ((sampler D hb).slot a))) =
      ∑ o : Outer F, outerMass o * ((1 / 3 : ℝ) * ∑ i : Fin 3, ∑ x, ∑ y,
      (D.weight x y : ℝ) * ((Fintype.card (Fin k → F) : ℝ)⁻¹ * ∑ s,
      ((Fintype.card (Fin (D.width x) → F) : ℝ)⁻¹ * ∑ h,
        f (actualRow D o x y h s) ((actualRow D o x y h s).1 i)))) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  change (∑ a : PositionedRow X Y F b k, (outerMass o *
    weight (fun x y => (D.weight x y : ℝ)) a) *
      f (sendRow D hb o a.2) ((sendRow D hb o a.2).1 a.1)) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, sum_weight]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  simp only [sendRow_eq_actualRow]
  exact UniformMaskPrefix.uniform_restrict (hb x)
    (fun h => f (actualRow D o x y h s) ((actualRow D o x y h s).1 i))

end Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier
