module

public import Papers.LowTotalDegree.BCSHalting.BaseGameMarginal
public import Papers.LowTotalDegree.BCSHalting.BaseAffineData

/-! The input operator solution gives the exact affine marginal: the only
row assignments that carry weight are legal, so their omitted pivot is
reconstructed without changing any on-row observable. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseAffineData

open QuantumParallelRepetition BaseGame BaseSpectral ConcreteVerifierPerfect
open ProjectiveLegalRows VerifierPerfectIncidence VerifierPerfectBits
open scoped ComplexOrder MatrixOrder BigOperators

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X] {m : ℕ}

open Classical in
theorem push_eq_on_nonzero {A B : Type} [Fintype A] [Fintype B] (M : POVM A (Fin m))
    (f g : A → B) (h : ∀ a, M.effect a ≠ 0 → f a = g a) :
    OutcomeRelabel.pushPOVM M f = OutcomeRelabel.pushPOVM M g := by
  apply povm_ext
  intro b
  simp only [OutcomeRelabel.pushPOVM, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : M.effect a = 0
  · simp [hz]
  · rw [h a hz]

noncomputable def affineProjectors {D : Layout X V} (S : OperatorSolution D m) :
    AffineProjectors (data D) m where
  left x := OutcomeRelabel.pushPOVM (S.rowPOVM x) (encode D x)
  right j := OutcomeRelabel.pushPOVM (S.variablePOVM j) (fun z _ => ofBool z)
  left_proj x := pushed_idempotent _ (fun a =>
    jointOn_idem _ (S.padded_commute x) _ a (S.padded_involutive x)) _
  right_proj j := pushed_idempotent _ (fun a => bitEffect_idem _ (S.involutive j) a) _
  marginal x j h := by
    have hw : 0 < (BaseGame.game D).questionWeight x j := by
      change 0 < (BaseGame.mass D x j : ℝ)
      exact_mod_cast h
    have hj := incidence_of_weight_pos D hw
    rw [← S.active_marginal x hj, push_comp, push_comp]
    apply push_eq_on_nonzero
    intro a ha
    have hl : legal D x a := by
      by_contra hn
      exact ha (S.illegal_zero x a hn)
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have he := congrFun (decode_encode D x a hl) j
    change zbit ((data D).signedAnswer x j (encode D x a) 0) = a j at he
    simpa only [Function.comp_apply, ofBool_zbit] using (congrArg ofBool he).symm

end Papers.LowTotalDegree.BCSHalting.BaseAffineData
