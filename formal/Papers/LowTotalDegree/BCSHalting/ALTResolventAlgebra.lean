module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Exact algebraic identities for the resolvent energy estimate of
ALT Lemma 3.2. They make no regularity or spectral-gap assumptions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventAlgebra

def commutator {R : Type} [Ring R] (a b : R) : R := a * b - b * a

section Ring
variable {R : Type} [Ring R]

theorem commutator_add (a b c : R) :
    commutator a (b + c) = commutator a b + commutator a c := by
  unfold commutator
  noncomm_ring

theorem commutator_mul (a b c : R) :
    commutator a (b * c) = commutator a b * c + b * commutator a c := by
  unfold commutator
  noncomm_ring

theorem commutator_smul {K : Type} [CommRing K] [Algebra K R] (t : K) (a b : R) :
    commutator a (t • b) = t • commutator a b := by
  unfold commutator
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

theorem resolvent_identity (A B D E : R) (hDA : D * A = 1) (hBE : B * E = 1) :
    D = E + D*(B-A)*E := by
  rw [mul_sub, sub_mul, mul_assoc D B E, hDA, hBE, mul_one, one_mul]
  abel

theorem inverse_commutator (A D u : R) (hAD : A * D = 1) (hDA : D * A = 1) :
    commutator u D = -(D * commutator u A * D) := by
  unfold commutator
  have h1 : D * (u * A) * D = D * u := by simp only [mul_assoc, hAD, mul_one]
  have h2 : D * (A * u) * D = u * D := by rw [← mul_assoc D A u, hDA, one_mul]
  rw [mul_sub, sub_mul, h1, h2]
  abel

theorem commutator_resolvent {K : Type} [CommRing K] [Algebra K R]
    (A B D E u f : R) (t : K) (hB : B - A = t • f)
    (hDA : D * A = 1) (hBE : B * E = 1) :
    commutator u D * f =
      commutator u E * f + t • (commutator u D * f * E * f) +
        t • (D * commutator u f * E * f) + t • (D * f * commutator u E * f) := by
  have he := resolvent_identity A B D E hDA hBE
  rw [hB] at he
  conv_lhs =>
    rw [he, commutator_add, commutator_mul, commutator_mul, commutator_smul]
  simp only [add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

theorem reexpansion (B D E : R) (hBE : B * E = 1) (hEB : E * B = 1) :
    D * B * D = E + (D-E) + (D-E) + (D-E)*B*(D-E) := by
  simp only [sub_mul, mul_sub, hEB, one_mul, mul_assoc D B E, hBE, mul_one]
  abel

theorem involution_commutator (u D : R) (hu : u * u = 1) :
    u * commutator u D = D - u * D * u := by
  rw [commutator, mul_sub, ← mul_assoc, hu, one_mul, mul_assoc]

end Ring

section Matrix
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_offDiagonal (u f D : Matrix n n ℂ)
    (hstar : uᴴ = u) (hF : fᴴ = f) (hu : u * u = 1) :
    Matrix.trace ((commutator u f)ᴴ * commutator u D) =
      2 * Matrix.trace (f * (D-u * D * u)) := by
  have h1 : Matrix.trace ((f * u) * (u * D)) = Matrix.trace (f * D) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc u u D, hu, Matrix.one_mul]
  have h2 : Matrix.trace ((u * f) * (u * D)) = Matrix.trace (f * (u * D * u)) := by
    rw [Matrix.mul_assoc u f, Matrix.trace_mul_comm u]
    simp only [Matrix.mul_assoc]
  have h3 : Matrix.trace ((u * f) * (D * u)) = Matrix.trace (f * D) := by
    rw [← Matrix.mul_assoc (u * f) D u, Matrix.trace_mul_comm _ u]
    rw [← Matrix.mul_assoc u (u * f) D, ← Matrix.mul_assoc u u f, hu, Matrix.one_mul]
  have h4 : Matrix.trace ((f * u) * (D * u)) = Matrix.trace (f * (u * D * u)) := by
    simp only [Matrix.mul_assoc]
  simp only [commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hstar, hF,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, h1, h2, h3, h4]
  ring

end Matrix

end Papers.LowTotalDegree.BCSHalting.ALTResolventAlgebra
