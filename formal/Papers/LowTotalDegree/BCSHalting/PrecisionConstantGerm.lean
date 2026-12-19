module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterRoots
public import Papers.LowTotalDegree.BCSHalting.EJPOneProjection
import Mathlib.Tactic

/-! The free coefficient algebra embeds via constant sequences into the
actual gate-germ ring. Literal root agreement identifies the fixed P₁
generators used in sign correction with those in the local SOS bound. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionConstantGerm

open Filter Matrix MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCircuitAction PrecisionGermGates PrecisionCanonicalCenterRoots
open FiniteMatrixSpecialization EJPOneProjection
open FourRelatorCompiler (Generator)

variable {ι : Type} (l : Filter ι)
  (f : ι → Fin 4 → RelatorExpr Generator) (w : ι → RelatorExpr Generator)

def constantCoeff : A →+* S l f w where
  toFun a := ⟨(fun _ : ι => a), constant_mem f w l a⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem constantCoeff_injective [NeBot l] : Function.Injective (constantCoeff l f w) := by
  intro a b h
  have he : (fun _ : ι => a) =ᶠ[l] (fun _ => b) :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  exact he.exists.choose_spec

variable (I : Type) [Fintype I] [DecidableEq I]

def constantEL : CorrectedCodeMatrixAction.elementary I A →*
    ElementaryGermAction.EL (n := I) l (S l f w) :=
  ((specialize (constantCoeff l f w)).comp
    (CorrectedCodeMatrixAction.elementary I A).subtype).codRestrict _
    (fun g => by
      obtain ⟨g, hg⟩ := g
      change specialize (constantCoeff l f w) g ∈ ElementaryGermAction.EL l (S l f w)
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, j, hij, a, rfl⟩ := hx
        rw [specialize_transvection]
        exact Subgroup.subset_closure ⟨i, j, hij, _, rfl⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul x y _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
      | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx)

theorem constantEL_root {i j : I} (hij : i ≠ j) (a : A) :
    constantEL l f w I (CorrectedCodeMatrixAction.root i j hij a) =
      ElementaryGermAction.root l (S l f w) (⟨(i, j), hij⟩, constantCoeff l f w a) := by
  apply Subtype.ext
  change specialize (constantCoeff l f w) (transvectionUnit i j hij a) = _
  exact specialize_transvection (constantCoeff l f w) hij a

theorem constantEL_injective [NeBot l] : Function.Injective (constantEL l f w I) := by
  intro a b h
  apply Subtype.ext
  apply Units.ext
  ext i j
  apply constantCoeff_injective l f w
  exact congrArg (fun g => g.val.val i j) h

theorem constantEL_columnGenerator (n : ℕ) (t : POneLetter (n + 1)) :
    constantEL l f w (Fin (n + 1 + 3)) (columnGenerator n t).val =
      ElementaryGermAction.root l (S l f w) (constantRoot n l f w t.val) := by
  exact constantEL_root l f w _ t.val.1.property
    (coeff (FreeAlgebra.ι (ZMod 2)) t.val.2)

end Papers.LowTotalDegree.BCSHalting.PrecisionConstantGerm
