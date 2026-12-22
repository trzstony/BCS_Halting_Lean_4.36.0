import NativeSequentialRawPath
import NativeSequentialPathScore
import NativeSequentialSparseLift

/-! Correctness of Gaussian-integer vector propagation along sparse
tensor-factor paths, with a common denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace HaltingLCS.NativeSequentialRawPath
open MIPRE.ValueApprox Matrix
open scoped BigOperators
noncomputable section

def vector (n : ℕ) (v : Vec) : Fin n → ℂ := fun i => (vget v i).toC

def sparseMatrix (n : ℕ) (g : Gates) (s : Step) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (liftEntry g s i j).toC

theorem pushVec_eq (n : ℕ) (g : Gates) (s : Step) (v : Vec) :
    vector n (pushVec n g s v) = sparseMatrix n g s *ᵥ vector n v := by
  funext i
  unfold vector pushVec vget
  rw [List.getD_eq_getElem _ _ (by simp)]
  rw [List.getElem_map,List.getElem_range]
  rw [toC_gsum_fin]
  simp [Matrix.mulVec, dotProduct, sparseMatrix, GInt.toC_mul]

def evalFinPath (n : ℕ) (g : Gates) (p : Path) (v : Fin n → ℂ) : Fin n → ℂ :=
  p.foldr (fun s u => sparseMatrix n g s *ᵥ u) v

theorem runPath_eq (n : ℕ) (g : Gates) (v : Vec) (p : Path) :
    vector n (runPath n g v p) = evalFinPath n g p (vector n v) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change vector n (pushVec n g s (runPath n g v p)) =
      sparseMatrix n g s *ᵥ evalFinPath n g p (vector n v)
    rw [pushVec_eq,ih]

def scaledPath (n : ℕ) (g : Gates) (k : ℂ) (p : Path) (v : Fin n → ℂ) : Fin n → ℂ :=
  p.foldr (fun s u => (k⁻¹ • sparseMatrix n g s) *ᵥ u) v

theorem scaledPath_eq (n : ℕ) (g : Gates) (k : ℂ) (p : Path) (v : Fin n → ℂ) :
    scaledPath n g k p (k⁻¹ • v) = (k⁻¹ ^ (p.length+1)) • evalFinPath n g p v := by
  induction p with
  | nil => simp [scaledPath,evalFinPath]
  | cons s p ih =>
    change (k⁻¹ • sparseMatrix n g s) *ᵥ scaledPath n g k p (k⁻¹ • v) =
      k⁻¹ ^ ((s :: p).length+1) • (sparseMatrix n g s *ᵥ evalFinPath n g p v)
    rw [ih,smul_mulVec,mulVec_smul,smul_smul,List.length_cons]
    simp only [pow_succ]
    rw [mul_comm (k⁻¹) _,mul_assoc]
    
theorem outputNorm_eq (n : ℕ) (v : Vec) :
    ((outputNorm n v).toInt : ℝ) = ∑ i : Fin n, ‖vector n v i‖ ^ 2 := by
  rw [outputNorm,toInt_psum_fin,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm]
  rw [← GInt.re_toC]
  unfold vector
  rw [GInt.toC_mul, GInt.toC_conj]
  simp [Complex.normSq_apply, Complex.mul_re, mul_comm]

/-- The classical transcript references only valid local entries. -/
def StepValid (n d : ℕ) (s : Step) : Prop :=
  ∀ i j : Fin n, ∀ a b,
    (s.2.getD i []).getD j none = some (a,b) → a < d ∧ b < d

def select (n d : ℕ) (s : Step) (i j : Fin n) : Option (Fin d × Fin d) :=
  ((s.2.getD i []).getD j none).bind fun p =>
    if h : p.1 < d ∧ p.2 < d then some (⟨p.1,h.1⟩,⟨p.2,h.2⟩) else none

theorem sparseLift_eq (n d k : ℕ) (s : Step) (g : Gates) (h : StepValid n d s) :
    HaltingLCS.NativeSequentialUnitaryDensity.sparseLift (select n d s)
        (mat (g.getD s.1 []) d k) =
      (k : ℂ)⁻¹ • sparseMatrix n g s := by
  ext i j
  rw [HaltingLCS.NativeSequentialUnitaryDensity.sparseLift_apply]
  change _ = (k : ℂ)⁻¹ * (liftEntry g s i j).toC
  unfold select liftEntry
  cases hp : (s.2.getD i []).getD j none with
  | none => simp [GInt.toC_zero]
  | some p =>
    obtain ⟨a,b⟩ := p
    have hab := h i j a b hp
    simp only [Option.bind_some, Option.map_some, Option.getD_some,dite_eq_left hab,
      Option.elim_some,mat,Matrix.of_apply]
    rw [div_eq_mul_inv,mul_comm]

theorem path_op_eq (n d k : ℕ) (g : Gates) (p : Path) (v : Vec)
    (h : ∀ s ∈ p, StepValid n d s) :
    HaltingLCS.NativeSequentialUnitaryDensity.pathOp (fun s : Step => s.1)
      (fun s => HaltingLCS.NativeSequentialUnitaryDensity.sparseLift (select n d s))
      (fun j => mat (g.getD j []) d k) p *ᵥ ((k : ℂ)⁻¹ • vector n v) =
    scaledPath n g k p ((k : ℂ)⁻¹ • vector n v) := by
  induction p with
  | nil => simp [HaltingLCS.NativeSequentialUnitaryDensity.pathOp,scaledPath]
  | cons b p ih =>
    rw [HaltingLCS.NativeSequentialUnitaryDensity.pathOp,← Matrix.mulVec_mulVec,
      sparseLift_eq n d k b g (h b (List.mem_cons_self ..)),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    rfl

open HaltingLCS.NativeSequentialUnitaryDensity (energy pathOp)

theorem energy_smul_any (n : ℕ) (v : Fin n → ℂ) (z : ℂ) :
    energy (z • v) = ‖z‖^2 * energy v := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply,smul_eq_mul,Complex.normSq_eq_norm_sq,mul_pow]

theorem vector_energy (n : ℕ) (v : Vec) :
    energy (vector n v) = ((outputNorm n v).toInt : ℝ) := by
  rw [outputNorm_eq]
  simp [energy,Complex.normSq_eq_norm_sq]

theorem energy_path (n d k : ℕ) (g : Gates) (p : Path) (v : Vec)
    (h : ∀ s ∈ p, StepValid n d s) (_hk : k ≠ 0) :
    (energy (pathOp (fun s : Step => s.1)
      (fun s => HaltingLCS.NativeSequentialUnitaryDensity.sparseLift (select n d s))
      (fun i => mat (g.getD i []) d k) p *ᵥ ((k : ℂ)⁻¹ • vector n v))) =
    ((outputNorm n (runPath n g v p)).toInt : ℝ) / (k : ℝ)^(2*(p.length+1)) := by
  rw [path_op_eq n d k g p v h,scaledPath_eq,← runPath_eq,energy_smul_any,vector_energy,
    norm_pow,norm_inv,Complex.norm_natCast,← pow_mul,inv_pow,Nat.mul_comm (p.length+1) 2]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

end
end HaltingLCS.NativeSequentialRawPath
#print axioms HaltingLCS.NativeSequentialRawPath.runPath_eq
#print axioms HaltingLCS.NativeSequentialRawPath.energy_path
