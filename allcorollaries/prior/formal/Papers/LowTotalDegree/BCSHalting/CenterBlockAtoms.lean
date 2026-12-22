module

public import Papers.LowTotalDegree.BCSHalting.CenterBlockTwirl
public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
import Mathlib.Tactic

/-! Center atoms and real coefficient form of the finite rank-class
matrix algebra. The atoms are the actual central block identities. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterBlockAtoms
open Matrix Finset CenterSignRounding CenterBlockTwirl
open scoped BigOperators Kronecker

variable {J : Type} [Fintype J] [DecidableEq J]
variable (n r : J → ℕ)
local notation "IX" => (Σ j, Fin (n j) × Fin (r j))
local notation "B" j => Matrix (Fin (n j)) (Fin (n j)) ℂ

def bits (j k : J) : B k := if j = k then 1 else 0

theorem bits_sum : (∑ j, bits n j) = 1 := by
  funext k
  rw [Finset.sum_apply]
  simp [bits]

omit [Fintype J] in
theorem bits_mul (i j : J) : bits n i * bits n j = if i = j then bits n i else 0 := by
  funext k
  by_cases hi : i = k
  · subst k
    by_cases hj : i = j
    · subst j
      simp [bits]
    · simp [bits, hj, Ne.symm hj]
  · by_cases hj : i = j
    · subst j
      simp [bits, hi]
    · simp [bits, hi, hj]

def atoms : Atoms J IX where
  p j := embed n r (bits n j)
  hermitian := by
    intro j
    change (embed n r (bits n j))ᴴ = _
    rw [← embed_star]
    congr 1
    funext k
    by_cases h : j = k <;> simp [bits, h]
  mul := by
    intro i j
    rw [← map_mul, bits_mul]
    by_cases h : i = j <;> simp [h]
  sum := by rw [← map_sum, bits_sum, map_one]

theorem embed_smul (c : ℂ) (X : ∀ j, B j) :
    embed n r (c • X) = c • embed n r X := by
  simp only [embed_apply, ← blockDiagonal'_smul]
  congr 1
  funext j
  change (c • X j) ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ) =
    c • (X j ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ))
  exact smul_kronecker _ _ _

theorem form_eq_embed (f : J → ℝ) :
    form (atoms n r) f = embed n r (fun j => (f j : ℂ) • (1 : B j)) := by
  simp only [form, atoms, ← embed_smul, ← map_sum]
  congr 1
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [bits]
  · intro j _ hj
    simp [bits, hj]
  · simp

theorem embedded_commutes_atom (j : J) (X : ∀ j, B j) :
    Commute (embed n r X) ((atoms n r).p j) := by
  change embed n r X * embed n r (bits n j) = embed n r (bits n j) * embed n r X
  rw [← map_mul, ← map_mul]
  congr 1
  funext k
  by_cases h : j = k <;> simp [bits, h]

end Papers.LowTotalDegree.BCSHalting.CenterBlockAtoms
