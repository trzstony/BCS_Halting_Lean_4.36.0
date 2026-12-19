module

public import Papers.LowTotalDegree.BCSHalting.MatrixSOSEffectiveCertificate
import Mathlib.Tactic

/-! The evaluated certificate only uses a word map and a correct equality
checker; no concrete presentation or matrix-group normal form is required. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSEffective

open ComplexGroupAlgebraStar GaussianRationalGroupAlgebra RationalSOSWordChecker
open MatrixRationalSOSCandidate MatrixSOSRelatorTests MatrixSOSEffectiveCertificate
open GroupAlgebraOperatorForm RationalSOSFreeGroupEvaluation
open EffectiveCommutatorSOS EffectiveMatrixSOS EffectiveConjugationError SlofstraSixRows
open MatrixConjugationRepresentation
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius ComplexOrder

variable {I G : Type} [Group G]

theorem difference_zero (gen : I → G) (eq : Word I → Word I → Bool)
    (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (p : Poly (Word I)) (c : Certificate (Word I))
    (h : accepts eq List.append wordInverse p c = true) :
    interpret (value gen) (difference p c) = 0 := by
  rw [accepts, Bool.and_eq_true] at h
  exact (polynomialZero_spec _ _ he _).mp h.2

theorem mem_pairs (gen : I → G) (eq : Word I → Word I → Bool)
    (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (p : Poly (Word I)) (u v : Word I) :
    (u, v) ∈ pairs eq p ↔
      u ∈ p.map Prod.fst ∧ v ∈ p.map Prod.fst ∧ value gen u = value gen v := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, he]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hEq⟩, rfl, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hEq⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hEq⟩
    exact ⟨a, ha, b, ⟨hb, hEq⟩, rfl, rfl⟩

theorem tests_true (gen : I → G) (eq : Word I → Word I → Bool)
    (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (p : Poly (Word I)) {w : Word I} (hw : w ∈ tests eq p) :
    value gen w = 1 := by
  obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.mp hw
  have hEq := ((mem_pairs gen eq he p u v).mp hp).2.2
  rw [value_append, value_wordInverse, hEq, mul_inv_cancel]

theorem tests_complete (gen : I → G) (eq : Word I → Word I → Bool)
    (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (p : Poly (Word I)) {u v : Word I}
    (hu : u ∈ p.map Prod.fst) (hv : v ∈ p.map Prod.fst) (hEq : value gen u = value gen v) :
    u ++ wordInverse v ∈ tests eq p :=
  List.mem_map.mpr ⟨(u, v), (mem_pairs gen eq he p u v).mpr ⟨hu, hv, hEq⟩, rfl⟩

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

theorem effective_bound (gen : I → G) (eq : Word I → Word I → Bool)
    (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode)
    (c : Certificate (Word I))
    (hc : accepts eq List.append wordInverse (rawCandidate S w C β) c = true)
    (hβ : 0 < PrimitiveGaussianCodes.ratValue β)
    (U : I → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (htest : ∀ r ∈ tests eq (difference (rawCandidate S w C β) c),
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
  let d := value gen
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
    obtain ⟨hv, hEq⟩ := representative_spec d p hu
    have ht := htest _ (tests_complete gen eq he p hu hv hEq.symm)
    rw [value_append, value_wordInverse, toleranceCode_spec] at ht
    change ‖π (asFree u) x - π (asFree v) x‖ ≤ _
    rw [eq_rep, eq_rep, ← map_sub, norm_normalizedVec]
    exact conjugation_error_of_test X hl hr (value U u) (value U v) ht
  have hzero : form x (fun j : Fin p.length =>
      embed (PrimitiveGaussianCodes.value (p.get j).2)) (fun j => y (d (p.get j).1)) = 0 := by
    change (∑ j : Fin p.length, (embed (PrimitiveGaussianCodes.value (p.get j).2) *
      ⟪x, y (d (p.get j).1)⟫_ℂ).re) = 0
    rw [← weight_interpret d (fun g => ⟪x, y g⟫_ℂ),
      difference_zero gen eq he target c hc, map_zero]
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

end Papers.LowTotalDegree.BCSHalting.AbstractSOSEffective
