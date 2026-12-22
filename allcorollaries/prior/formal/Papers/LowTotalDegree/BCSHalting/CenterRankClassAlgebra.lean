module

public import Papers.LowTotalDegree.BCSHalting.CenterBlockRealTwirl
public import Papers.LowTotalDegree.BCSHalting.CenterBoundedTwirl
public import Papers.LowTotalDegree.BCSHalting.TracialInternalHermitian
import Mathlib.Tactic

/-! An actual finite rank-class model, transported to the original
coordinates, supplies internal unitaries and real center averages for
the tracial commutant argument. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassAlgebra
open Matrix Finset Filter CenterSignRounding CenterBlockTwirl CenterBlockAtoms
open CenterAtomTransport CenterBlockRealTwirl CenterScalarTwirl
open CenterBoundedTwirl TracialInternalHermitian TracialMatrixQuotient
open scoped BigOperators

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable (n r : J → ℕ)
variable (T : Matrix (Σ j : J, Fin (n j) × Fin (r j))
  (Σ j : J, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] Matrix K K ℂ)
local notation "B" j => Matrix (Fin (n j)) (Fin (n j)) ℂ
local notation "D" => Matrix K K ℂ

def embedAlg : (∀ j, B j) →ₐ[ℂ] D where
  __ := T.toRingEquiv.toRingHom.comp (embed n r)
  commutes' c := by
    change T (embed n r (algebraMap ℂ (∀ j, B j) c)) = algebraMap ℂ D c
    rw [Algebra.algebraMap_eq_smul_one, embed_smul, map_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]

def rankAlgebra : Subalgebra ℂ D := (embedAlg n r T).range

theorem in_rankAlgebra (X : D) :
    X ∈ rankAlgebra n r T ↔ ∃ Y : ∀ j, B j, transported n r T Y = X := Iff.rfl

theorem rankAlgebra_star (X : D) (hX : X ∈ rankAlgebra n r T) :
    Xᴴ ∈ rankAlgebra n r T := by
  obtain ⟨Y, rfl⟩ := (in_rankAlgebra n r T X).1 hX
  refine (in_rankAlgebra n r T _).2 ⟨fun j => (Y j)ᴴ, ?_⟩
  change T (embed n r (fun j => (Y j)ᴴ)) = star (T (embed n r Y))
  rw [embed_star]
  exact map_star T (embed n r Y)

theorem atoms_mem (j : J) :
    (mapAtoms T (atoms n r)).p j ∈ rankAlgebra n r T :=
  (in_rankAlgebra n r T _).2 ⟨bits n j, rfl⟩

theorem atoms_central (j : J) (X : D) (hX : X ∈ rankAlgebra n r T) :
    Commute X ((mapAtoms T (atoms n r)).p j) := by
  obtain ⟨Y, rfl⟩ := (in_rankAlgebra n r T X).1 hX
  exact (embedded_commutes_atom n r j Y).map T

variable [∀ j, NeZero (n j)]

theorem unit_mem (s : ∀ j, Choice (n j)) :
    (U n r T s).val ∈ rankAlgebra n r T :=
  (in_rankAlgebra n r T _).2 ⟨fun j => (twist (s j)).val, rfl⟩

end Papers.LowTotalDegree.BCSHalting.CenterRankClassAlgebra
