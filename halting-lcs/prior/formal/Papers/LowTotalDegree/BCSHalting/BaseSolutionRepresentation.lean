module

public import Papers.LowTotalDegree.BCSHalting.HaltingCompiledGapOrdered
import Mathlib.Tactic

/-! Exact finite-dimensional representations of the actual ordered
solution quotient, with its central generator represented by minus identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSolutionRepresentation

open Matrix Finset BaseGame BaseRowOrder BaseStrategyApproximationOrdered BaseWeightedRelators
open BaseSolutionPresentationOrdered BaseRestrictionGap SlofstraSixRows HaltingConjugacyWords
open scoped Matrix.Norms.Frobenius

variable {X V : Type} [DecidableEq V] {D : Layout X V} {m : ℕ}
variable (O : Order D) (S : OperatorSolution D m)

def val (j : V) : U (Fin m) :=
  asUnitary (S.reflection j) (S.selfAdjoint j) (S.involutive j)

omit [DecidableEq V] in
theorem val_square (j : V) : val S j * val S j = 1 :=
  Subtype.ext (S.involutive j)

omit [DecidableEq V] in
theorem val_commute (x : X) (i : V) (hi : i ∈ D.support x)
    (j : V) (hj : j ∈ D.support x) : Commute (val S i) (val S j) :=
  Subtype.ext (S.rowCommute x i hi j hj).eq

set_option backward.isDefEq.respectTransparency false in
theorem val_row (x : X) : eval (val S) (O.letters x) = signedUnitary (Fin m) (D.rhs x) := by
  let f := Submonoid.subtype (U (Fin m))
  have hl : (O.letters x).toFinset.noncommProd S.reflection
      (fun i hi j hj _ =>
        S.rowCommute x i ((O.toFinset_eq x) ▸ hi) j ((O.toFinset_eq x) ▸ hj)) =
      ((O.letters x).map S.reflection).prod :=
    Finset.noncommProd_toFinset _ _ _ (O.nodup x)
  have hp : ((O.letters x).map S.reflection).prod = BaseSpectral.sign (D.rhs x) • 1 := by
    rw [← hl]
    rw [Finset.noncommProd_congr (O.toFinset_eq x) (g := S.reflection) (fun _ _ => rfl)]
    exact S.rowProduct x
  apply Subtype.ext
  change f (eval (val S) (O.letters x)) = _
  unfold eval
  rw [map_list_prod, List.map_map]
  change ((O.letters x).map S.reflection).prod = _
  rw [hp]
  cases D.rhs x <;> simp [signedUnitary, BaseSpectral.sign, Unitary.coe_neg]

theorem val_check (c : Check D) :
    eval (val S) (word D O c) * signedUnitary (Fin m) (sign D c) = 1 := by
  cases c with
  | inl x =>
    change eval (val S) (O.letters x) * signedUnitary (Fin m) (D.rhs x) = 1
    rw [val_row O S]
    cases D.rhs x <;> simp [signedUnitary]
  | inr c =>
    change eval (val S) [c.val.2.1, c.val.2.2, c.val.2.1, c.val.2.2] * 1 = 1
    let i := c.val.2.1
    let j := c.val.2.2
    have hc := val_commute S c.val.1 i c.property.1 j c.property.2.1
    simp only [eval_cons, eval_nil, mul_one, ← mul_assoc]
    change val S i * val S j * val S i * val S j = 1
    rw [mul_assoc (val S i * val S j), hc.symm.mul_mul_mul_comm,
      val_square, val_square, one_mul]

private theorem eq_one_of_hs_le_zero [Nonempty (Fin m)] (B : U (Fin m))
    (h : hsDistance B 1 ≤ 0) : B = 1 := by
  have hden : 0 < Real.sqrt (Fintype.card (Fin m) : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast Fintype.card_pos (α := Fin m)
  have hp : ‖(B : Matrix (Fin m) (Fin m) ℂ) - 1‖ ≤ 0 := by
    simpa only [zero_mul, Submonoid.coe_one] using (div_le_iff₀ hden).1 h
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hp (norm_nonneg _)))

theorem true_relator [Nonempty (Fin m)] (r : checkIdx D) :
    liftTuple (val S) (relator D O r) = 1 := by
  apply eq_one_of_hs_le_zero
  apply all_relators_error D O (val S) (val_square S) (le_refl 0) _ r
  intro c
  rw [val_check O S]
  simp only [hsDistance, sub_self, norm_zero, zero_div, le_refl]

/-- The reflection family induces the exact representation of its own
compiled quotient. -/
def representation [Nonempty (Fin m)] : SolutionGroup O →* U (Fin m) :=
  PresentedGroup.toGroup (f := Sum.elim (val S) (fun _ => -1)) (by
    rintro r ⟨i, rfl⟩
    exact true_relator O S i)

theorem representation_J [Nonempty (Fin m)] :
    representation O S (q O (J V)) = -1 :=
  PresentedGroup.toGroup.of _

end Papers.LowTotalDegree.BCSHalting.BaseSolutionRepresentation
