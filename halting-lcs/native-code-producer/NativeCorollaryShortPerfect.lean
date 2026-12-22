import CompactAffineTransport

set_option autoImplicit false
namespace HaltingLCS.CompactAffineTransport

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open BaseAffineData AffineGameReuse VerifierPerfectBits

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

theorem compact_perfect_of_operator
    (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)
    {m : ℕ} (hm : 0 < m) (O : BaseGame.OperatorSolution D m) :
    ∃ S : Strategy (compact D h₃), S.winProbability = 1 := by
  obtain ⟨S,hS⟩ := O.exists_perfect hm
  let fa (x : X) (a : V → Bool) : Fin 2 → ZMod 2 := padBits (encode D x a)
  let fb := fun (_ : V) (c : Bool) (_ : Fin 1) => ofBool c
  let T : Strategy (compact D h₃) := OutcomeLegalize.pushBoth S fa fb
  have hWin : S.winProbability ≤ T.winProbability := by
    apply OutcomeLegalize.pushBoth_win_le S fa fb rfl
    intro x j a z _ hp
    obtain ⟨_, hl, hz⟩ := of_decide_eq_true hp
    change (asGame (data D) (width_le D h₃)).predicate x j (fa x a) (fb j z) = true
    apply (asGame_predicate_pad (data D) (width_le D h₃) _ _ _ _).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have he : zbit ((data D).signedAnswer x j (encode D x a) 0) = z :=
      (congrFun (decode_encode D x a hl) j).trans hz
    exact (congrArg ofBool he).symm.trans (ofBool_zbit _)
  exact ⟨T,le_antisymm T.winProbability_le_one (hS ▸ hWin)⟩

end HaltingLCS.CompactAffineTransport

#print axioms HaltingLCS.CompactAffineTransport.compact_perfect_of_operator
