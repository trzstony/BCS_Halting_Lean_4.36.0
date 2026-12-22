module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixCoarea
import Mathlib.Tactic

/-! Spectral coarea for an arbitrary Hermitian matrix and an arbitrary
finite family of unitaries, with a genuine spectral projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTHermitianCoarea

open Matrix ALTMatrixCoarea BaseSpectralCutEstimate SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

def basis (u : unitary (Matrix n n ℂ)) := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u

theorem basis_norm (u : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖basis u X‖ = ‖X‖ := by
  change ‖(u : Matrix n n ℂ) * X * ((star u : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ = _
  rw [frobenius_mul_unitary, frobenius_unitary_mul]

def pull (u : unitary (Matrix n n ℂ)) (U : k → unitary (Matrix n n ℂ)) (g : k) :
    unitary (Matrix n n ℂ) :=
  ⟨(basis u).symm (U g : Matrix n n ℂ), Unitary.map_mem (basis u).symm (U g).property⟩

omit [Fintype k] in
theorem basis_pull (u : unitary (Matrix n n ℂ)) (U : k → unitary (Matrix n n ℂ)) (g : k) :
    basis u (pull u U g : Matrix n n ℂ) = (U g : Matrix n n ℂ) :=
  (basis u).apply_symm_apply _

theorem transported_energy (u : unitary (Matrix n n ℂ))
    (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    energy U (basis u X) = energy (pull u U) X := by
  unfold energy
  refine Finset.sum_congr rfl fun g _ => ?_
  conv_lhs =>
    rw [← basis_pull u U g, ← map_mul, ← map_mul, ← map_sub, basis_norm]

def spectralCut {X : Matrix n n ℂ} (hX : X.IsHermitian) (s : ℝ) : Matrix n n ℂ :=
  basis hX.eigenvectorUnitary (cut (ALTSpectralCoarea.cut hX.eigenvalues s))

theorem spectralCut_isProj {X : Matrix n n ℂ} (hX : X.IsHermitian) (s : ℝ) :
    (spectralCut hX s)ᴴ = spectralCut hX s ∧
      spectralCut hX s * spectralCut hX s = spectralCut hX s := by
  constructor
  · change star (basis _ (cut _)) = basis _ (cut _)
    rw [← map_star]
    exact congrArg (basis hX.eigenvectorUnitary) (cut_hermitian _)
  · unfold spectralCut
    rw [← map_mul, cut_idempotent]

theorem spectralCut_commutes {X : Matrix n n ℂ} (hX : X.IsHermitian) (s : ℝ) :
    Commute X (spectralCut hX s) := by
  let u := hX.eigenvectorUnitary
  let v := hX.eigenvalues
  have he : X = basis u (BaseSchmidtMismatch.weight v) := hX.spectral_theorem
  let P := basis u (cut (ALTSpectralCoarea.cut v s))
  unfold Commute SemiconjBy
  change X * P = P * X
  rw [he, ← map_mul, ← map_mul]
  apply congrArg (basis u)
  simp only [cut, BaseSchmidtMismatch.weight, Matrix.diagonal_mul_diagonal, mul_comm]

/-- ALT's spectral coarea, expressed on a finite interval. Its
Frobenius norm normalization is made explicit rather than assumed. -/
theorem exists_spectral_threshold (U : k → unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (a b : ℝ) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b - a) * energy U (spectralCut hX s) ≤
        √((Fintype.card k : ℝ) * Fintype.card n) * √(energy U X) := by
  let u := hX.eigenvectorUnitary
  let v := hX.eigenvalues
  have he : X = basis u (BaseSchmidtMismatch.weight v) := hX.spectral_theorem
  obtain ⟨s, ha, hb, hs⟩ := exists_diagonal_threshold (pull u U) v a b hab
  refine ⟨s, ha, hb, ?_⟩
  have hE : energy U X = energy (pull u U) (BaseSchmidtMismatch.weight v) := by
    rw [he, transported_energy]
  rw [hE, spectralCut, transported_energy]
  exact hs

end Papers.LowTotalDegree.BCSHalting.ALTHermitianCoarea
