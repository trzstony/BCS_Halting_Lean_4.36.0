import Papers.LowTotalDegree.BCSHalting.UpstreamGame

set_option autoImplicit false
namespace HaltingLCS.NativeMatrixInclusion

open Matrix
open scoped ComplexOrder

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def incl (e : ι ↪ κ) : Matrix κ ι ℂ := by
  classical
  exact Matrix.of fun k i => if k = e i then 1 else 0

omit [Fintype ι] in
theorem incl_compress (e : ι ↪ κ) (M : Matrix κ κ ℂ) :
    (incl e)ᴴ * M * incl e = M.submatrix e e := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, incl, Matrix.of_apply]
  simp [apply_ite star]

omit [Fintype ι] in
theorem incl_adjoint [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) : (incl e)ᴴ * incl e = 1 := by
  classical
  simpa only [Matrix.mul_one, Matrix.submatrix_one_embedding] using incl_compress e (1 : Matrix κ κ ℂ)

def push (e : ι ↪ κ) (M : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  incl e * M * (incl e)ᴴ

omit [Fintype κ] in
theorem push_pos (e : ι ↪ κ) {M : Matrix ι ι ℂ} (h : M.PosSemidef) : (push e M).PosSemidef :=
  h.mul_mul_conjTranspose_same (incl e)

theorem push_trace (e : ι ↪ κ) (M : Matrix ι ι ℂ) :
    Matrix.trace (push e M) = Matrix.trace M := by
  classical
  unfold push
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, incl_adjoint, Matrix.one_mul]

theorem push_trace_mul (e : ι ↪ κ) (M : Matrix ι ι ℂ) (K : Matrix κ κ ℂ) :
    Matrix.trace (push e M * K) = Matrix.trace (M * K.submatrix e e) := by
  unfold push
  rw [Matrix.mul_assoc (incl e * M), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((incl e)ᴴ * K * incl e) M, incl_compress]

end

end HaltingLCS.NativeMatrixInclusion
