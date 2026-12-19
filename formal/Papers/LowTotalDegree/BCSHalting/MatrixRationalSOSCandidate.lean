module

public import Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSSearch
public import Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSCandidate
import Mathlib.Tactic

/-! The raw polynomial searched by the actual matrix-group algorithm is
exactly the manuscript's candidate. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSCandidate

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GaussianRationalSOSCandidate GaussianRationalSOSResidual RationalSOSWordChecker
open MatrixRationalSOSSearch
open HaltingGroupWitness (Word wordInverse)
open scoped ComplexGroupAlgebraStar BigOperators

variable {I : Type}

def monomial (w : Word I) : Poly (Word I) := [(w, PrimitiveGaussianCodes.oneG)]

def rawDefect (w : Word I) : Poly (Word I) :=
  let d := monomial [] ++ polynomialNeg (monomial w)
  polynomialMul List.append (polynomialStar wordInverse d) d

def rawCandidate (S : List (Word I)) (w : Word I)
    (C β : PrimitiveGaussianCodes.RatCode) : Poly (Word I) :=
  polynomialScale C (S.flatMap rawDefect) ++ polynomialNeg (rawDefect w) ++
    polynomialScale (PrimitiveGaussianCodes.mulCode β (1, 0, 1)) (monomial [])

theorem interpret_monomial (n : ℕ) (label : I → MatrixMachineWitness.Letter n) (w : Word I) :
    interpret (denote n label) (monomial w) = ofGroup (denote n label w) := by
  simp [monomial, ofGroup, MonoidAlgebra.of_apply]

theorem interpret_rawDefect (n : ℕ) (label : I → MatrixMachineWitness.Letter n) (w : Word I) :
    interpret (denote n label) (rawDefect w) = (defect (denote n label w)).val := by
  rw [rawDefect, interpret_mul _ List.append (denote_append n label),
    interpret_star _ _ (denote_inverse n label), interpret_append, interpret_neg,
    interpret_monomial, interpret_monomial, denote_nil, map_one, ← sub_eq_add_neg]
  rfl

private theorem interpret_energy (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) :
    interpret (denote n label) (S.flatMap rawDefect) =
      (S.map fun w => (defect (denote n label w)).val).sum := by
  induction S with
  | nil => rfl
  | cons w S ih => simp [interpret_rawDefect, ih]

theorem interpret_rawCandidate (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode) :
    interpret (denote n label) (rawCandidate S w C β) =
      (candidate (fun j : Fin S.length => denote n label (S.get j)) (denote n label w)
        (PrimitiveGaussianCodes.ratValue C : ℝ) (PrimitiveGaussianCodes.ratValue β : ℝ)).val := by
  have half : PrimitiveGaussianCodes.ratValue (1, 0, 1) = 1 / 2 := by
    norm_num [PrimitiveGaussianCodes.ratValue, PrimitiveGaussianCodes.denominator]
  rw [rawCandidate, interpret_append, interpret_append, interpret_scale, interpret_energy,
    interpret_neg, interpret_rawDefect, interpret_scale, PrimitiveGaussianCodes.ratValue_mul,
    half, interpret_monomial, denote_nil, map_one]
  simp only [candidate, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.coe_sum, identity, ← sub_eq_add_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  simp only [mul_one_div, List.get_eq_getElem]

/-- The genuine Hilbert-space bound, used only to prove search termination. -/
def DisplacementBound (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C : PrimitiveGaussianCodes.RatCode) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ∀ (π : group n label →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
      ‖π (denote n label w) ξ - ξ‖ ^ 2 ≤ (PrimitiveGaussianCodes.ratValue C : ℝ) *
        ∑ j : Fin S.length, ‖π (denote n label (S.get j)) ξ - ξ‖ ^ 2

theorem rawCandidate_has_certificate (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β)
    (h : DisplacementBound n label S w C) :
    RationalSOS (interpret (denote n label) (rawCandidate S w C β)) := by
  rw [interpret_rawCandidate]
  exact candidate_rationalSOS_of_bound _ _ _ _ hβ h

variable [Encodable I]

/-- Run the exact §6 search. Only raw words and natural coefficients
affect execution; the analytic displacement bound is erased. -/
def certificate (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β) (h : DisplacementBound n label S w C) :
    Certificate (Word I) :=
  search n label (rawCandidate S w C β) (rawCandidate_has_certificate n label S w C β hβ h)

theorem certificate_spec (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β) (h : DisplacementBound n label S w C) :
    let c := certificate n label S w C β hβ h
    (∀ q ∈ c, 0 ≤ PrimitiveGaussianCodes.ratValue q.1) ∧
      ((interpretCert (denote n label) c).map term).sum =
        (candidate (fun j : Fin S.length => denote n label (S.get j)) (denote n label w)
          (PrimitiveGaussianCodes.ratValue C : ℝ) (PrimitiveGaussianCodes.ratValue β : ℝ)).val := by
  dsimp only [certificate]
  rw [← interpret_rawCandidate]
  exact search_spec _ _ _ _

end Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSCandidate
