module

public import Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
public import Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier

/-! The comparison branch can be listed using only a fixed trace-bit table,
field arithmetic and rational weights. Its public law agrees with the
audited comparison sampler, including when several draws give one row. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RationalComparisonRows

open ThreeVariableVerifierCore QuantumParallelRepetition RationalVerifierCode
open ComparisonRowSampling ComparisonOperatorCauchy ConcreteComparisonVerifier
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {b k : ℕ}

/-- The table is fixed once for the selected finite field. The specification
is a proof, and not part of the table lookup performed by the compiler. -/
structure TraceTable (F : Type) [Field F] [Algebra (ZMod 2) F] where
  bit : F → Bool
  correct : ∀ z, bit z = decide (Algebra.trace (ZMod 2) F z ≠ 0)

/-- When field elements have fixed numeric labels the trace column can be
stored as an ordinary Boolean list. -/
def tableLookup {q : ℕ} (bits : List Bool) (size : bits.length = q)
    (e : F ≃ Fin q) (z : F) : Bool :=
  bits.get ((Fin.cast size.symm) (e z))

omit [Fintype F] [DecidableEq F] in
theorem exists_trace_list {q : ℕ} (e : F ≃ Fin q) :
    ∃ bits : List Bool, ∃ size : bits.length = q,
      ∀ z, tableLookup bits size e z = decide (Algebra.trace (ZMod 2) F z ≠ 0) := by
  let f (i : Fin q) := decide (Algebra.trace (ZMod 2) F (e.symm i) ≠ 0)
  refine ⟨List.ofFn f, List.length_ofFn, fun z => ?_⟩
  simp [tableLookup, f]

abbrev RowIndex (X Y F : Type) [Zero F] (b k : ℕ) :=
  Outer F × Row X Y F b k

/-- Move the independent slot coin outside the row index. -/
def indexEquiv : (RowIndex X Y F b k × Fin 3) ≃ Sample X Y F b k where
  toFun w := (w.1.1, w.2, w.1.2)
  invFun w := ((w.1, w.2.2), w.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def rowMass (D : AffineGameReuse.Data X Y k) (a : RowIndex X Y F b k) : ℚ :=
  (Fintype.card (TraceIndex F) : ℚ)⁻¹ * (Fintype.card F : ℚ)⁻¹ *
    (D.weight a.2.1.1 a.2.1.2 * (Fintype.card (Fin b → F) : ℚ)⁻¹ *
      (Fintype.card (Fin k → F) : ℚ)⁻¹)

omit [Algebra (ZMod 2) F] in
theorem rowMass_nonneg (D : AffineGameReuse.Data X Y k) (a : RowIndex X Y F b k) :
    0 ≤ rowMass D a := by
  unfold rowMass
  have := D.nonnegative a.2.1.1 a.2.1.2
  positivity

omit [Algebra (ZMod 2) F] in
theorem cast_mass (D : AffineGameReuse.Data X Y k) (a : RowIndex X Y F b k × Fin 3) :
    (↑(rowMass D a.1 / 3) : ℝ) = ConcreteComparisonVerifier.mass D (indexEquiv a) := by
  simp only [rowMass, Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_ofNat,
    ConcreteComparisonVerifier.mass, outerMass, ComparisonFiberGame.mass, weight, indexEquiv,
    Equiv.coe_fn_mk]
  ring

omit [Algebra (ZMod 2) F] in
theorem rowMass_normalized (D : AffineGameReuse.Data X Y k) :
    ∑ a : RowIndex X Y F b k, rowMass D a = 1 := by
  have h := Fintype.sum_equiv (indexEquiv (F := F) (X := X) (Y := Y) (b := b) (k := k))
    (fun a => (↑(rowMass D a.1 / 3) : ℝ)) (ConcreteComparisonVerifier.mass D) (cast_mass D)
  rw [ConcreteComparisonVerifier.mass_normalized, Fintype.sum_prod_type] at h
  have hh (a : RowIndex X Y F b k) : (3 : ℝ) * (↑(rowMass D a / 3) : ℝ) = ↑(rowMass D a) := by
    simp only [Rat.cast_div, Rat.cast_ofNat]
    ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change (∑ a, (3 : ℝ) * (↑(rowMass D a / 3) : ℝ)) = 1 at h
  simp only [hh] at h
  exact_mod_cast h

/-- The compiler uses only the stored trace bit, not Mathlib's abstract
linear-algebra trace definition. -/
def eqRow (T : TraceTable F) (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (a : RowIndex X Y F b k) : Equation (Variable (F := F) D) :=
  (fun i => sendVar D hb a.1 (name (AffineGameReuse.paddedLinear D) a.2 i),
    T.bit ((a.1.1.val • (fun i => algebraMap (ZMod 2) F (D.offset a.2.1.1 a.2.1.2 i)))
      ⬝ᵥ a.2.2.2))

omit [Fintype F] [DecidableEq F] in
theorem eqRow_eq (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (a : RowIndex X Y F b k) :
    eqRow T D hb a = sendRow D hb a.1 a.2 := by
  exact Prod.ext rfl (T.correct _)

def code (T : TraceTable F) (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    Code (RowIndex X Y F b k) (Variable (F := F) D) where
  row := eqRow T D hb
  mass := rowMass D
  nonneg := rowMass_nonneg D
  normalized := rowMass_normalized D
  distinct a := by rw [eqRow_eq]; exact sendRow_injective D hb _ _

theorem game_eq (T : TraceTable F) (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    ThreeVariableVerifierCore.game (RationalVerifierCode.sampler (code T D hb)) =
      ThreeVariableVerifierCore.game (ConcreteComparisonVerifier.sampler (F := F) D hb) := by
  apply game_eq_of_equiv _ _ indexEquiv (cast_mass D)
  · exact fun a => eqRow_eq T D hb a.1
  · intro a
    change (eqRow T D hb a.1).1 a.2 = (sendRow D hb a.1.1 a.1.2).1 a.2
    rw [eqRow_eq]

end Papers.LowTotalDegree.BCSHalting.RationalComparisonRows
