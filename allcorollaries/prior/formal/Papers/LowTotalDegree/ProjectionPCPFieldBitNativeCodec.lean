module

public import Papers.LowTotalDegree.TupleBinaryResidueInverse
public import Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients
import Mathlib.Tactic

/-! The native coefficient packets are exactly the binary power-basis
coordinates of the actual quotient field; no field lookup table is used. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec

open Polynomial Papers.LowTotalDegree.Tuple

local notation "Bit" => ZMod 2

abbrev Modulus {k : ℕ} (m : Vector Bit (k + 1)) : Polynomial Bit :=
  polynomialFromWire m.get

def coefficientBasis {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) : AdjoinRoot (Modulus m) ≃ₗ[Bit] (Fin k → Bit) :=
  ((AdjoinRoot.powerBasis' hm).basis.equivFun).trans
    (LinearEquiv.funCongrLeft Bit Bit (finCongr hd.symm))

theorem coefficientBasis_decode {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (v : Vector Bit k) :
    coefficientBasis m hm hd (residueDecode m v) = v.get := by
  funext i
  have hd' : (Modulus m).degree = (k : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
  have hV : residuePolynomial v %ₘ Modulus m = residuePolynomial v :=
    (modByMonic_eq_self_iff hm).mpr ((residuePolynomial_degree v).trans_eq hd'.symm)
  change (AdjoinRoot.powerBasisAux' hm).repr (residueDecode m v) (Fin.cast hd.symm i) = v.get i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, residueDecode, AdjoinRoot.modByMonicHom_mk, hV,
    residuePolynomial_coeff]
  exact dite_eq_left i.isLt

theorem coefficientBasis_symm_apply {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (v : Vector Bit k) :
    (coefficientBasis m hm hd).symm v.get = residueDecode m v := by
  apply (coefficientBasis m hm hd).injective
  rw [LinearEquiv.apply_symm_apply, coefficientBasis_decode]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec
