import AuxiliarySLRoots
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.AuxiliaryGap

open scoped LinearAlgebra.Projectivization Topology

noncomputable section

abbrev Points (F : Type) [Field F] := ℙ F (Fin 3 → F)

variable (F : Type) [Field F]

def projectivePerm : SL3 F →* Equiv.Perm (Points F) :=
  MulAction.toPermHom (SL3 F) (Points F)

/-- Mathlib already contains the determinant-adjusted double transitivity
of the special linear action, so no Gaussian elimination is needed here. -/
theorem projective_two_transitive (i j k l : Points F) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ g, projectivePerm F g i = k ∧ projectivePerm F g j = l :=
  MulAction.is_two_pretransitive_iff.mp
    (inferInstance : MulAction.IsMultiplyPretransitive (SL3 F) (Points F) 2) hij hkl

theorem points_card [Finite F] :
    Nat.card (Points F) = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F)]
  norm_num [Finset.sum_range_succ]
  ring

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- One may choose a larger field than the minimum. This explicit choice
grows and leaves room for every coefficient in the encoder at index n. -/
abbrev AuxiliaryField (needed n : ℕ) := GaloisField 2 (needed + n + 1)

theorem auxiliaryField_card (needed n : ℕ) :
    Nat.card (AuxiliaryField needed n) = 2 ^ (needed + n + 1) :=
  GaloisField.card 2 _ (by omega)

theorem auxiliary_size (needed n : ℕ) :
    needed + n ≤ Nat.card (Points (AuxiliaryField needed n)) - 1 := by
  rw [points_card, auxiliaryField_card, Nat.add_sub_cancel]
  have hl : needed + n + 1 < 2 ^ (needed + n + 1) := Nat.lt_two_pow_self
  omega

end

end HaltingLCS.AuxiliaryGap
