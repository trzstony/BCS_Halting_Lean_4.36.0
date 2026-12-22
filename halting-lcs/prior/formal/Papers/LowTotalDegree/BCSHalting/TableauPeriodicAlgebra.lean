module

public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicCompiler
public import Papers.LowTotalDegree.BCSHalting.FourRelatorCompiler

/-! Compose the actual machine-to-Wang compiler with the executable
four-relator algebra construction. No halting/tiling or tiling/algebra
implication is taken as a premise. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauPeriodicAlgebra

open Turing FourRelatorCompiler RelatorExpr
open TableauPeriodicRules TableauPeriodicCompiler

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- An executable list of four integer-coefficient expressions, interpreted
over characteristic two, with a fixed separating fifth expression. -/
def equationsOf (M : TM0.Machine Γ Λ) (input : List Γ) : Fin 4 → RelatorExpr Generator :=
  FourRelatorCompiler.equations (compile M input)

theorem halts_iff_finite_equation_model (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (v : Generator → R), eval v witness ≠ 0 ∧ ∀ i, eval v (equationsOf M input i) = 0 :=
  (compile_periodic_iff_halts M input).symm.trans
    (doubly_periodic_iff_finite_equation_model (compile M input))

theorem halts_iff_finite_four_relator_model (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) Generator →ₐ[ZMod 2] R),
        φ witness.polynomial ≠ 0 ∧ ∀ i, φ (equationsOf M input i).polynomial = 0 :=
  (compile_periodic_iff_halts M input).symm.trans
    (doubly_periodic_iff_finite_four_relator_model (compile M input))

end Papers.LowTotalDegree.BCSHalting.TableauPeriodicAlgebra
