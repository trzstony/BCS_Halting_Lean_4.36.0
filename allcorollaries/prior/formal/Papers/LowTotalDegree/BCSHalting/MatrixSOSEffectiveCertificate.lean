module

public import Papers.LowTotalDegree.BCSHalting.MatrixSOSRelatorTests
public import Papers.LowTotalDegree.BCSHalting.MatrixConjugationRepresentation
public import Papers.LowTotalDegree.BCSHalting.RationalSOSFreeGroupEvaluation
import Mathlib.Tactic

/-! Exact implementation of the §6 certificate-to-relator bound. Every
equality used to collect the certificate is emitted as an actual true
relator. Its Hilbert--Schmidt evaluation uses the free-group representation,
so approximate truth is sufficient. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixSOSEffectiveCertificate

open GaussianRationalGroupAlgebra GaussianRationalSOSResidual RationalSOSWordChecker
open MatrixRationalSOSSearch MatrixRationalSOSCandidate MatrixSOSRelatorTests
open GroupAlgebraOperatorForm RationalSOSFreeGroupEvaluation
open EffectiveCommutatorSOS EffectiveMatrixSOS EffectiveConjugationError SlofstraSixRows
open MatrixConjugationRepresentation
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius ComplexOrder

variable {I : Type}

private noncomputable def representative {G : Type} (d : Word I → G) (p : Poly (Word I))
    (g : G) : Word I := by
  classical
  exact if h : ∃ w ∈ p.map Prod.fst, d w = g then h.choose else []

private theorem representative_spec {G : Type} (d : Word I → G)
    (p : Poly (Word I)) {u : Word I} (hu : u ∈ p.map Prod.fst) :
    representative d p (d u) ∈ p.map Prod.fst ∧ d (representative d p (d u)) = d u := by
  classical
  have h : ∃ w ∈ p.map Prod.fst, d w = d u := ⟨u, hu, rfl⟩
  rw [representative, dite_eq_left h]
  exact h.choose_spec

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The normalized Hilbert--Schmidt norm of the additive commutator. -/
noncomputable def commutatorNorm (U : unitary (Matrix m m ℂ)) (X : Matrix m m ℂ) : ℝ :=
  ‖(U : Matrix m m ℂ) * X - X * (U : Matrix m m ℂ)‖ / Real.sqrt (Fintype.card m : ℝ)

theorem effective_bound (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (c : Certificate (Word I))
    (hc : accepts (eqWord n label) List.append wordInverse (rawCandidate S w C β) c = true)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β)
    (U : I → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (htest : ∀ r ∈ tests (eqWord n label) (difference (rawCandidate S w C β) c),
      hsDistance (value U r) 1 ≤
        (PrimitiveGaussianCodes.ratValue (toleranceCode β (difference (rawCandidate S w C β) c))
          : ℝ)) :
    commutatorNorm (value U w) X ^ 2 ≤
      (PrimitiveGaussianCodes.ratValue C : ℝ) *
        (∑ j : Fin S.length, commutatorNorm (value U (S.get j)) X ^ 2) +
        (PrimitiveGaussianCodes.ratValue β : ℝ) := by
  let target := rawCandidate S w C β
  let p := difference target c
  let x := normalizedVec X
  let π := rep.comp (FreeGroup.lift U)
  let d := denote n label
  let y := fun g => π (asFree (representative d p g)) x
  let e := rationalTolerance (PrimitiveGaussianCodes.ratValue β) (massBound p)
  have hε : 0 ≤ (e : ℝ) := by exact_mod_cast (rationalTolerance_pos hβ (massBound p)).le
  have eq_rep (r : Word I) : π (asFree r) x = normalizedVec (conjugate (value U r) X) := by
    simp only [π, MonoidHom.comp_apply, lift_asFree, x, rep_apply_normalized]
  have hn (j : Fin p.length) : ‖π (asFree (p.get j).1) x - y (d (p.get j).1)‖ ≤
      2 * (e : ℝ) := by
    let u := (p.get j).1
    let v := representative d p (d u)
    have hu : u ∈ p.map Prod.fst := List.mem_map.mpr ⟨p.get j, List.get_mem .., rfl⟩
    obtain ⟨hv, he⟩ := representative_spec d p hu
    have ht := htest _ (tests_complete n label p hu hv he.symm)
    rw [value_append, value_wordInverse, toleranceCode_spec] at ht
    change ‖π (asFree u) x - π (asFree v) x‖ ≤ _
    rw [eq_rep, eq_rep, ← map_sub, norm_normalizedVec]
    exact conjugation_error_of_test X hl hr (value U u) (value U v) ht
  have hzero : form x (fun j : Fin p.length =>
      embed (PrimitiveGaussianCodes.value (p.get j).2)) (fun j => y (d (p.get j).1)) = 0 := by
    change (∑ j : Fin p.length, (embed (PrimitiveGaussianCodes.value (p.get j).2) *
      ⟪x, y (d (p.get j).1)⟫_ℂ).re) = 0
    rw [← weight_interpret d (fun g => ⟪x, y g⟫_ℂ), difference_zero n label target c hc, map_zero]
  have hpert := form_perturbation x (normalizedVec_mem_unitBall X hl)
    (fun j : Fin p.length => embed (PrimitiveGaussianCodes.value (p.get j).2))
    (fun j => π (asFree (p.get j).1) x) (fun j => y (d (p.get j).1)) _ hn
  rw [← expect_interpret asFree π x p, hzero, sub_zero] at hpert
  have hb := rationalTolerance_budget hβ (massBound p)
    (fun j : Fin p.length => embed (PrimitiveGaussianCodes.value (p.get j).2)) (massBound_upper p)
  have herr := (le_abs_self _).trans (hpert.trans hb)
  have hc' := hc
  rw [accepts, Bool.and_eq_true, List.all_eq_true] at hc'
  have hpos := expand_nonnegative π x c (fun q hq => (PrimitiveGaussianCodes.ratNonneg_spec _).mp
    (hc'.1 q hq))
  change expect π x (interpret asFree (expand List.append wordInverse c ++ polynomialNeg target))
    ≤ _ at herr
  rw [interpret_append, interpret_neg, map_add, map_neg, interpret_candidate_free,
    expect_candidate] at herr
  have hnorm : ‖x‖ ^ 2 ≤ 1 := by
    have hx : ‖x‖ ≤ 1 := normalizedVec_mem_unitBall X hl
    nlinarith only [hx, norm_nonneg x, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1 + ‖x‖ by positivity)]
  have hβr : (0 : ℝ) < PrimitiveGaussianCodes.ratValue β := by exact_mod_cast hβ
  have hbudget := mul_le_mul_of_nonneg_left hnorm (show
    0 ≤ (PrimitiveGaussianCodes.ratValue β : ℝ) / 2 by positivity)
  have hnormWord (r : Word I) : ‖π (asFree r) x - x‖ =
      commutatorNorm (value U r) X := by
    simpa only [π, MonoidHom.comp_apply, lift_asFree, x, commutatorNorm] using
      norm_rep_displacement (value U r) X
  simp_rw [hnormWord] at herr
  linarith only [herr, hpos, hbudget]

variable [Encodable I]

/-- The finite true-relator list and tolerance computed by the §6 compiler. -/
def compile (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β) (h : DisplacementBound n label S w C) :
    List (Word I) × PrimitiveGaussianCodes.RatCode :=
  let c := certificate n label S w C β hβ h
  let p := difference (rawCandidate S w C β) c
  (tests (eqWord n label) p, toleranceCode β p)

theorem compile_true (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β) (h : DisplacementBound n label S w C) :
    ∀ r ∈ (compile n label S w C β hβ h).1, denote n label r = 1 :=
  fun _ hr => tests_true n label _ hr

theorem compile_positive (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β) (h : DisplacementBound n label S w C) :
    0 < PrimitiveGaussianCodes.ratValue (compile n label S w C β hβ h).2 := by
  dsimp [compile]
  rw [toleranceCode_spec]
  exact rationalTolerance_pos hβ _

theorem compile_bound (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β) (h : DisplacementBound n label S w C)
    (U : I → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (htest : ∀ r ∈ (compile n label S w C β hβ h).1,
      hsDistance (value U r) 1 ≤
        (PrimitiveGaussianCodes.ratValue (compile n label S w C β hβ h).2 : ℝ)) :
    commutatorNorm (value U w) X ^ 2 ≤
      (PrimitiveGaussianCodes.ratValue C : ℝ) *
        (∑ j : Fin S.length, commutatorNorm (value U (S.get j)) X ^ 2) +
        (PrimitiveGaussianCodes.ratValue β : ℝ) := by
  apply effective_bound n label S w C β (certificate n label S w C β hβ h)
    _ hβ U X hl hr htest
  exact RationalSOSWordSearch.find_spec _ _ _ _ _

end Papers.LowTotalDegree.BCSHalting.MatrixSOSEffectiveCertificate
