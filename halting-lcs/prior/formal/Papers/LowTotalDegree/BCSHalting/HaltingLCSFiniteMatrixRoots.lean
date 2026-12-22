module

public import Papers.LowTotalDegree.BCSHalting.CorrectedCodeMatrixAction
public import Papers.LowTotalDegree.BCSHalting.MatrixBlockFactorEntries
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTable
import Mathlib.Tactic

/-! Interpret the actual short root patterns over the finite algebra
obtained from a marked periodic tableau, before converting to LCS. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteMatrixRoots

open Matrix FiniteMatrixSpecialization MatrixGroupWords MatrixBlockDecomposition
open MatrixBlockFactorEntries

variable {I A B : Type} [Fintype I] [DecidableEq I] [Ring A] [Ring B]

def coeffRoot (φ : A →+* B) (i j : I) (h : i ≠ j) (a : A) : (Matrix I I B)ˣ :=
  transvectionUnit i j h (φ a)

theorem coeffRoot_add (φ : A →+* B) {i j : I} (h : i ≠ j) (a b : A) :
    coeffRoot φ i j h (a+b) = coeffRoot φ i j h a * coeffRoot φ i j h b := by
  simp only [coeffRoot, map_add, transvectionUnit_mul]

theorem coeffRoot_relator (φ : A →+* B) {i j : I} (h : i ≠ j) (a : A) (ha : φ a = 0) :
    coeffRoot φ i j h a = 1 := by
  rw [coeffRoot, ha, transvectionUnit_zero]

theorem coeffRoot_marker (φ : A →+* B) {i j : I} (h : i ≠ j) (a : A) (ha : φ a ≠ 0) :
    coeffRoot φ i j h a ≠ 1 :=
  transvection_ne_one h ha

theorem coeffRoot_compatible (φ : A →+* B) (i j k l : I)
    (hij : i ≠ j) (hkl : k ≠ l) (hj : j ≠ k) (hi : i ≠ l) (a b : A) :
    coeffRoot φ i j hij a * coeffRoot φ k l hkl b =
      coeffRoot φ k l hkl b * coeffRoot φ i j hij a :=
  congrArg Subtype.val
    (CorrectedCodeMatrixAction.root_commute i j k l hij hkl hj hi.symm (φ a) (φ b))

theorem coeffRoot_chain (φ : A →+* B) (i j k : I) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (a b : A) :
    coeffRoot φ i j hij a * coeffRoot φ j k hjk b *
      (coeffRoot φ i j hij a)⁻¹ * (coeffRoot φ j k hjk b)⁻¹ = coeffRoot φ i k hik (a*b) := by
  simp only [coeffRoot, map_mul]
  exact MatrixGroupWords.transvection_comm hij hjk hik (φ a) (φ b)

theorem coeffRoot_involution [Algebra (ZMod 2) B] (φ : A →+* B) (i j : I)
    (h : i ≠ j) (a : A) : coeffRoot φ i j h a * coeffRoot φ i j h a = 1 := by
  apply transvectionUnit_involutory
  have ht : (2 : B) = 0 := by
    change ((2 : ℕ) : B) = 0
    rw [← map_natCast (algebraMap (ZMod 2) B), show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
  rw [← two_mul, ht, zero_mul]

def permutationUnit (σ : Equiv.Perm I) : (Matrix I I B)ˣ :=
  (Matrix.permMatrixHom (R := B) (n := I)).toHomUnits σ

theorem permutation_covariance (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : B) :
    permutationUnit (B := B) σ * transvectionUnit i j hij a *
      (permutationUnit (B := B) σ)⁻¹ =
        transvectionUnit (σ i) (σ j) (σ.injective.ne hij) a := by
  apply Units.ext
  change (σ⁻¹.permMatrix B) * (1 + Matrix.single i j a) * (σ.permMatrix B) =
    1 + Matrix.single (σ i) (σ j) a
  change ((σ.symm.toPEquiv.toMatrix : Matrix I I B) * _) *
    (σ.toPEquiv.toMatrix : Matrix I I B) = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rw [Matrix.submatrix_submatrix]
  change (1 + Matrix.single i j a).submatrix σ.symm σ.symm = _
  change (1 : Matrix I I B).submatrix σ.symm σ.symm +
    (Matrix.single i j a).submatrix σ.symm σ.symm = _
  rw [Matrix.submatrix_one_equiv σ.symm, Matrix.submatrix_single_equiv σ.symm σ.symm]
  rfl


variable {J : Type} [Fintype J] [DecidableEq J] [Algebra (ZMod 2) B]

/-- Coefficients of the whole first-block table are mapped by the same
unital algebra map as the coefficient-one elementary labels. -/
def table : Matrix.SpecialLinearGroup I (ZMod 2) →* (Matrix (I ⊕ J) (I ⊕ J) B)ˣ :=
  (leftDiag J).comp ((specialize (algebraMap (ZMod 2) B)).comp
    (Matrix.SpecialLinearGroup.coeMonoidHom.toHomUnits))

theorem table_multiplication (g h : Matrix.SpecialLinearGroup I (ZMod 2)) :
    table (J := J) (B := B) g * table (J := J) (B := B) h = table (g*h) :=
  (map_mul (table (J := J) (B := B)) g h).symm

theorem table_one_entry (g : Matrix.SpecialLinearGroup I (ZMod 2))
    (i j : I) (hij : i ≠ j) (hg : (g : Matrix I I (ZMod 2)) = 1 + Matrix.single i j 1) :
    table (J := J) (B := B) g =
      transvectionUnit (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) 1 := by
  change leftDiag J (specialize (algebraMap (ZMod 2) B)
    (Matrix.SpecialLinearGroup.coeMonoidHom.toHomUnits g)) = _
  have he : Matrix.SpecialLinearGroup.coeMonoidHom.toHomUnits g =
      transvectionUnit i j hij (1 : ZMod 2) := Units.ext hg
  rw [he, specialize_transvection, map_one, leftDiag_transvection]

theorem table_on_permutation {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    table (J := J) (B := B) (HaltingLCSExtendTable.permTable r σ) =
        permutationUnit (Equiv.Perm.sumCongr σ (1 : Equiv.Perm J)) := by
  apply Units.ext
  change Matrix.fromBlocks
    ((algebraMap (ZMod 2) B).mapMatrix (σ⁻¹.permMatrix (ZMod 2))) 0 0 1 =
      ((Equiv.Perm.sumCongr σ (1 : Equiv.Perm J))⁻¹).permMatrix B
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.Perm.inv_def, Equiv.Perm.sumCongr, Equiv.Perm.one_def, Matrix.one_apply,
      Pi.single_apply, eq_comm]

theorem table_covariance {r : ℕ} (σ : Equiv.Perm (Fin r)) (i j : Fin r ⊕ J)
    (hij : i ≠ j) (a : B) :
    let σ' := Equiv.Perm.sumCongr σ (1 : Equiv.Perm J)
    let u := table (J := J) (B := B) (HaltingLCSExtendTable.permTable r σ)
    u * transvectionUnit i j hij a * u⁻¹ =
      transvectionUnit (σ' i) (σ' j) (σ'.injective.ne hij) a := by
  dsimp only
  rw [table_on_permutation, permutation_covariance]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteMatrixRoots
