import NativeAdaptiveUnitaryLegal
import Papers.LowTotalDegree.BCSHalting.VidickDilation

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators ComplexOrder MatrixOrder

abbrev packIndex (d a : ℕ) := (finProdFinEquiv : Fin d × Fin a ≃ Fin (d*a))

def packedEmbed (d a : ℕ) (b0 : Fin a) : Matrix (Fin (d*a)) (Fin d) ℂ :=
  (ancillaEmbed (Fin d) b0).submatrix (packIndex d a).symm id

theorem packedEmbed_isometry (d a : ℕ) (b0 : Fin a) :
    (packedEmbed d a b0)ᴴ * packedEmbed d a b0 = 1 := by
  unfold packedEmbed
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ancillaEmbed_isometry]
  rfl

theorem packed_projection (d a : ℕ) (b : Fin a) :
    (ancillaProj (Fin d) b).submatrix (packIndex d a).symm (packIndex d a).symm =
      answerProjector (d*a) a b := by
  ext i j
  by_cases h : i = j
  · subst j
    change (Matrix.diagonal (fun p : Fin d × Fin a => if p.2 = b then (1 : ℂ) else 0))
      ((packIndex d a).symm i) ((packIndex d a).symm i) = _
    rw [Matrix.diagonal_apply_eq]
    simp only [answerProjector,Matrix.diagonal_apply_eq]
    simp [Fin.ext_iff]
  · have h' : (packIndex d a).symm i ≠ (packIndex d a).symm j :=
      fun e => h ((packIndex d a).symm.injective e)
    simp only [ancillaProj,answerProjector,Matrix.submatrix_apply,Matrix.diagonal_apply_ne _ h',
      Matrix.diagonal_apply_ne _ h]

/-- For any finite POVM and a fixed zero output register, a single packed
unitary followed by a residue projector compresses to those exact effects.
The embedding is independent of the POVM (hence of the query). -/
theorem exists_packed_unitary {d a : ℕ} (b0 : Fin a)
    (E : Fin a → Matrix (Fin d) (Fin d) ℂ)
    (hpos : ∀ b, (E b).PosSemidef) (hsum : ∑ b, E b = 1) :
    ∃ U : Matrix (Fin (d*a)) (Fin (d*a)) ℂ, U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ b, (packedEmbed d a b0)ᴴ * ((Uᴴ * answerProjector (d*a) a b * U) *
        packedEmbed d a b0) = E b := by
  obtain ⟨V, hV, hE⟩ := exists_isometry_of_povm hpos hsum
  obtain ⟨W,hW,hWV⟩ := exists_unitary_extending b0 hV
  let e := (packIndex d a).symm
  let U := W.submatrix e e
  have hU : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ _ e,hW,
      Matrix.submatrix_one_equiv]
  refine ⟨U,Matrix.mem_unitaryGroup_iff'.mpr hU,?_⟩
  intro b
  have huE : U * packedEmbed d a b0 = V.submatrix e id := by
    unfold U packedEmbed
    rw [Matrix.submatrix_mul_equiv _ _ _ e,hWV]
  have hproj := packed_projection d a b
  have hh : (V.submatrix e id)ᴴ * (answerProjector (d*a) a b * (V.submatrix e id)) = E b := by
    rw [← hproj,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ _ e,
      Matrix.submatrix_mul_equiv _ _ _ e,hE]
    rfl
  rw [← huE] at hh
  rw [← hh]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end HaltingLCS.NativeSequentialUnitaryDensity

#print axioms HaltingLCS.NativeSequentialUnitaryDensity.exists_packed_unitary
