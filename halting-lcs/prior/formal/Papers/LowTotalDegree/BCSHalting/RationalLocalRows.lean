module

public import Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
public import Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines
public import Papers.LowTotalDegree.BCSHalting.ConcreteLocalVerifier

/-! Rational local row weights and executable equation generation. The
saved code weights each line and each distinct ordered index pair uniformly. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RationalLocalRows

open QuantumParallelRepetition ThreeVariableVerifierCore LocalVerifierSampler RationalVerifierCode
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype X] [Fintype Y] {n k q : ℕ}

abbrev DrawRow (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :=
  Line F n × DistinctPair F

def drawMass (_a : DrawRow F n) : ℚ :=
  (Fintype.card (DrawRow F n) : ℚ)⁻¹

theorem drawMass_normalized (hn : 0 < n) : ∑ a : DrawRow F n, drawMass a = 1 := by
  let : Nonempty (Line F n) := line_nonempty hn
  have h : (Fintype.card (DrawRow F n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [drawMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

theorem cast_drawMass (a : DrawRow F n) (i : Fin 3) :
    (↑(drawMass a / 3) : ℝ) = LocalVerifierSampler.drawMass (a.1, a.2, i) := by
  simp only [drawMass, LocalVerifierSampler.drawMass, Fintype.card_prod, Fintype.card_fin]
  push_cast
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

abbrev LeftRow (D : AffineGameReuse.Data X Y k) :=
  Σ x : X, DrawRow F (D.width x + 1)

abbrev RightRow (Y F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :=
  Y × DrawRow F k

def xMass (D : AffineGameReuse.Data X Y k) (x : X) : ℚ := ∑ y, D.weight x y

def yMass (D : AffineGameReuse.Data X Y k) (y : Y) : ℚ := ∑ x, D.weight x y

def leftMass (D : AffineGameReuse.Data X Y k) (a : LeftRow (F := F) D) : ℚ :=
  xMass D a.1 * drawMass a.2

def rightMass (D : AffineGameReuse.Data X Y k) (a : RightRow Y F k) : ℚ :=
  yMass D a.1 * drawMass a.2

def leftCode [CharP F 2] (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) :
    Code (LeftRow (F := F) D) (Variable (F := F) D) where
  row a := CanonicalVerifierLines.equation e a.2.1 a.2.2 (leftAddress D a.1 a.2.1.val)
  mass := leftMass D
  nonneg a := by
    unfold leftMass xMass drawMass
    exact mul_nonneg (Finset.sum_nonneg fun y _ => D.nonnegative a.1 y) (by positivity)
  normalized := by
    rw [Fintype.sum_sigma]
    simp only [leftMass, ← Finset.mul_sum, drawMass_normalized (Nat.zero_lt_succ _), mul_one,
      xMass, D.normalized]
  distinct a := CanonicalVerifierLines.equation_injective e _ _
    (leftAddress_injective D a.1 a.2.1.val)

def rightCode [CharP F 2] (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (hk : 0 < k) :
    Code (RightRow Y F k) (Variable (F := F) D) where
  row a := CanonicalVerifierLines.equation e a.2.1 a.2.2 (rightAddress D a.1 a.2.1.val)
  mass := rightMass D
  nonneg a := by
    unfold rightMass yMass drawMass
    exact mul_nonneg (Finset.sum_nonneg fun x _ => D.nonnegative x a.1) (by positivity)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [rightMass, ← Finset.mul_sum, drawMass_normalized hk, mul_one, yMass]
    rw [Finset.sum_comm, D.normalized]
  distinct a := CanonicalVerifierLines.equation_injective e _ _
    (rightAddress_injective D a.1 a.2.1.val)

theorem cast_leftMass (D : AffineGameReuse.Data X Y k) (a : LeftRow (F := F) D) (i : Fin 3) :
    (↑(leftMass D a / 3) : ℝ) =
      LocalVerifierSampler.xMass D a.1 * LocalVerifierSampler.drawMass (a.2.1, a.2.2, i) := by
  rw [← cast_drawMass, leftMass, mul_div_assoc, Rat.cast_mul]
  simp only [xMass, LocalVerifierSampler.xMass, Rat.cast_sum]

theorem cast_rightMass (D : AffineGameReuse.Data X Y k) (a : RightRow Y F k) (i : Fin 3) :
    (↑(rightMass D a / 3) : ℝ) =
      LocalVerifierSampler.yMass D a.1 * LocalVerifierSampler.drawMass (a.2.1, a.2.2, i) := by
  rw [← cast_drawMass, rightMass, mul_div_assoc, Rat.cast_mul]
  simp only [yMass, LocalVerifierSampler.yMass, Rat.cast_sum]

end Papers.LowTotalDegree.BCSHalting.RationalLocalRows
