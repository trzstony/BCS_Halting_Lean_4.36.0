import BalancedCoefficients
import FiniteRootEncoder

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Matrix Finset
open scoped BigOperators

noncomputable section

variable {V n : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype n] [DecidableEq n]

def balancedLabel {N : ℕ} (s : Fin N) : V :=
  (Fintype.equivFin V).symm (cyclicLabel (Fintype.card_pos (α := V)) s)

theorem balancedLabel_frequency {N : ℕ} (hle : Fintype.card V ≤ N) (a : V) :
    let m := (#{s ∈ (Finset.univ : Finset (Fin N)) | balancedLabel s = a} : ℝ)
    (1 : ℝ) / (2 * (Fintype.card V : ℝ)) ≤ m / N ∧ m / N ≤ 2 / Fintype.card V := by
  dsimp only
  have he (s : Fin N) : balancedLabel s = a ↔
      cyclicLabel (Fintype.card_pos (α := V)) s = (Fintype.equivFin V) a := by
    unfold balancedLabel
    exact Equiv.symm_apply_eq _
  simp only [he]
  exact cyclic_frequency (Fintype.card_pos (α := V)) hle ((Fintype.equivFin V) a)

/-- The actual encoder for an arbitrary coefficient space and an
auxiliary dimension large enough to contain every coefficient. -/
theorem balanced_encoder_worst_root {N d : ℕ} [AddCommGroup V] [Module (ZMod 2) V]
    (hle : Fintype.card V ≤ N) (b : Module.Basis (Fin d) (ZMod 2) V)
    (T : V →+ Additive (unitary (Matrix n n ℂ))) (X : Matrix n n ℂ) (a : V) :
    rootEnergy (T a).toMul X ≤
      4 * rootEnergy (blocks (fun s : Fin N => (T (balancedLabel s)).toMul))
        (embed (S := Fin N) X) := by
  let _ : NeZero N := ⟨(Fintype.card_pos.trans_le hle).ne'⟩
  exact encoder_worst_root b balancedLabel (fun z => by
    simpa only [Fintype.card_fin] using (balancedLabel_frequency hle z).1) T X a

end

end HaltingLCS.CenterWalk
