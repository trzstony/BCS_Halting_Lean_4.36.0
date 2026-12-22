module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendAlgebra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic

/-! Chosen-basis interface of Halting-LCS.tex §5: the input linear space has
coordinates supported on the distinguished unit and arbitrary letters. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendInput

open HaltingLCSExtendSplits HaltingLCSExtendWords HaltingLCSExtendWords.Base
open scoped commutatorElement

variable {I S E G : Type*} [Group G] [AddCommGroup E] [Module (ZMod 2) E]
variable {K : Geometry I}

abbrev Coordinates (S : Type*) := Option S →₀ ZMod 2

def basisDigit (a : Option S) : Coordinates S := Finsupp.single a 1

universe u

/-- A nonzero vector can be made the distinguished basis vector, even when
the coefficient space is infinite-dimensional. -/
theorem exists_coordinates {D : Type u} [AddCommGroup D] [Module (ZMod 2) D]
    (unit : D) (hu : unit ≠ 0) :
    ∃ S : Type u, ∃ coords : Coordinates S ≃ₗ[ZMod 2] D,
      coords (basisDigit none) = unit := by
  classical
  let hu' : LinearIndepOn (ZMod 2) id ({unit} : Set D) :=
    (linearIndepOn_singleton_iff (ZMod 2)).2 hu
  let unitIdx : hu'.extend (Set.subset_univ _) :=
    ⟨unit, hu'.subset_extend (Set.subset_univ _) (Set.mem_singleton unit)⟩
  let b := (Module.Basis.extend hu').reindex (Equiv.optionSubtypeNe unitIdx).symm
  refine ⟨_, b.repr.symm, ?_⟩
  rw [basisDigit, ← b.repr_self, LinearEquiv.symm_apply_apply, Module.Basis.reindex_apply]
  exact Module.Basis.extend_apply_self hu' unitIdx

def basisWord : Option S → FreeMonoid S
  | none => FreeMonoid.ofList []
  | some a => FreeMonoid.ofList [a]

def first : Coordinates S →ₗ[ZMod 2] BinaryAlgebra S :=
  Finsupp.linearCombination (ZMod 2) fun a => oneWord (basisWord a)

@[simp] theorem first_basis (a : Option S) : first (basisDigit a) = oneWord (basisWord a) := by
  simp [first, basisDigit]

theorem basisWord_injective : Function.Injective (basisWord (S := S)) := by
  intro a b h
  have he := congrArg FreeMonoid.toList h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · change [] = [b] at he
    cases he
  · change [a] = [] at he
    cases he
  · change [a] = [b] at he
    injection he with hab
    rw [hab]

theorem first_coeff (x : Coordinates S) (b : Option S) :
    (first x).coeff (basisWord b) = x b := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [MonoidAlgebra.coeff_add, hx, hy]
  | single a c =>
    rw [first, Finsupp.linearCombination_single, MonoidAlgebra.coeff_smul_apply]
    by_cases hab : a = b
    · subst a
      rw [oneWord, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
    · have hba : basisWord b ≠ basisWord a := basisWord_injective.ne (Ne.symm hab)
      rw [oneWord, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hba, smul_zero,
        Finsupp.single_eq_of_ne (Ne.symm hab)]

theorem first_injective : Function.Injective (first (S := S)) := by
  intro x y h
  ext b
  rw [← first_coeff x b, ← first_coeff y b, h]

@[simp] theorem first_unit : first (basisDigit (none : Option S)) = (1 : BinaryAlgebra S) := by
  rw [first_basis]
  rfl

/-- The entire linear copy of the input space generates the free algebra:
it contains the unit and each single letter. -/
theorem first_generates :
    Algebra.adjoin (ZMod 2) (Set.range (first (S := S))) = ⊤ := by
  let P := Algebra.adjoin (ZMod 2) (Set.range (first (S := S)))
  apply top_unique
  intro x _
  change x ∈ P
  have hw (w : List S) : oneWord (FreeMonoid.ofList w) ∈ P := by
    induction w with
    | nil => exact P.one_mem
    | cons s w ih =>
      have hs : oneWord (FreeMonoid.ofList [s]) ∈ P := by
        apply Algebra.subset_adjoin
        exact ⟨basisDigit (some s), first_basis _⟩
      have hh := P.mul_mem hs ih
      rwa [oneWord, oneWord, MonoidAlgebra.single_mul_single, mul_one] at hh
  refine MonoidAlgebra.induction_on x ?_ (fun _ _ => P.add_mem) (fun r _ h => P.smul_mem h r)
  intro w
  exact hw (FreeMonoid.toList w)

/-- Data after identifying the smaller coefficient space with the finite
support coordinates of its chosen basis. For this extension, bilinearity
is not needed as an extra hypothesis: given the full product identities,
the proof works even with the weaker interface below. -/
structure Input (K : Geometry I) (S E G : Type*)
    [Group G] [AddCommGroup E] [Module (ZMod 2) E] where
  X : I → I → (E →+ Additive G)
  includeD : Coordinates S →ₗ[ZMod 2] E
  beta : Coordinates S → Coordinates S → E
  unit_left : ∀ a, beta (basisDigit none) a = includeD a
  unit_right : ∀ a, beta a (basisDigit none) = includeD a
  commute : ∀ i j k l e f, K.Allowed i j → K.Allowed k l → Compatible i j k l →
    Commute (X i j e).toMul (X k l f).toMul
  product : ∀ i j k a b, K.Allowed i j → K.Allowed j k → i ≠ k →
    ⁅(X i j (includeD a)).toMul, (X j k (includeD b)).toMul⁆ = (X i k (beta a b)).toMul

namespace Input

variable (P : Input K S E G)

def toBase : Base K E S G where
  X i j e := (P.X i j e).toMul
  atom a := P.includeD (basisDigit a)
  beta a b := P.beta (basisDigit a) (basisDigit b)
  unit_left a := P.unit_left _
  unit_right a := P.unit_right _
  commute i j k l e f := P.commute i j k l e f
  square i j e _ := by
    have hz : e + e = 0 := by
      rw [← two_smul (ZMod 2) e, show (2 : ZMod 2) = 0 by decide, zero_smul]
    have h := congrArg (fun z => (P.X i j z).toMul) hz
    change ((P.X i j) (e + e)).toMul = ((P.X i j) 0).toMul at h
    rw [map_add, map_zero] at h
    exact h
  product i j k a b := P.product i j k (basisDigit a) (basisDigit b)

/-- Agreement on *every* vector in the smaller space, not only on the
basis vectors used in the word construction. -/
theorem agrees_first {i j : I} (hij : K.Allowed i j) (a : Coordinates S) :
    (P.toBase.poly hij (first a)).toMul = (P.X i j (P.includeD a)).toMul := by
  have h : (P.toBase.poly hij).comp first.toAddMonoidHom =
      (P.X i j).comp P.includeD.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro c b
    fin_cases b
    · change P.toBase.poly hij (first (Finsupp.single c 0)) =
        P.X i j (P.includeD (Finsupp.single c 0))
      simp
    · apply Additive.toMul.injective
      change (P.toBase.poly hij (first (basisDigit c))).toMul =
        (P.X i j (P.includeD (basisDigit c))).toMul
      rw [first_basis, poly_word]
      cases c <;> rfl
  exact congrArg (fun f : Coordinates S →+ Additive G => (f a).toMul) h

/-- The coefficients of a product and the original product datum in E give
the same ROOT, even though the vectors may differ as free polynomials. -/
theorem agrees_beta {i k : I} (hik : K.Allowed i k) (a b : Coordinates S) :
    (P.toBase.poly hik (first a * first b)).toMul = (P.X i k (P.beta a b)).toMul := by
  let j := mid hik
  have hj : K.Via i k j := mid_via hik
  have he := P.toBase.poly_product hj.1 hj.2 hik.1 (first a) (first b)
  rw [P.agrees_first hj.1, P.agrees_first hj.2] at he
  exact he.symm.trans (P.product i j k a b hj.1 hj.2 hik.1)

/-- The manuscript's gate equation. It equates group elements without
adding a corresponding equation to the free algebra. -/
theorem gate_transfer {i k : I} (hik : K.Allowed i k) {a b c : Coordinates S}
    (h : P.beta a b = P.includeD c) :
    (P.toBase.poly hik (first a * first b)).toMul = (P.toBase.poly hik (first c)).toMul := by
  rw [P.agrees_beta hik a b, h, P.agrees_first hik c]

/-- Index equivariance assuming it only on the prescribed first space.
Choose phi to be conjugation for the manuscript statement. -/
theorem equivariant (phi : G →* G) (sigma : I → I)
    (hsigma : ∀ i j, K.Allowed i j → K.Allowed (sigma i) (sigma j))
    (hinput : ∀ i j a, K.Allowed i j →
      phi (P.X i j (P.includeD a)).toMul = (P.X (sigma i) (sigma j) (P.includeD a)).toMul)
    {i j : I} (hij : K.Allowed i j) (u : BinaryAlgebra S) :
    phi (P.toBase.poly hij u).toMul = (P.toBase.poly (hsigma i j hij) u).toMul :=
  P.toBase.poly_equivariant phi sigma hsigma (fun i j a hij => hinput i j (basisDigit a) hij) hij u

end Input

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendInput
