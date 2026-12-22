module

public import Papers.LowTotalDegree.BCSHalting.AbstractSOSEffective
public import Papers.LowTotalDegree.BCSHalting.AbstractSOSListComputable
public import Papers.LowTotalDegree.BCSHalting.MatrixSOSCompilerComputable
import Mathlib.Tactic

/-! Total, exact rational certificate search over an arbitrary group with a
computable word-problem test. The existence proof is erased from the search. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSCompiler

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GaussianRationalSOSCandidate GaussianRationalSOSResidual RationalSOSWordChecker
open RationalSOSWordSearch MatrixRationalSOSCandidate MatrixSOSRelatorTests
open AbstractSOSEffective EffectiveCommutatorSOS EffectiveMatrixSOS SlofstraSixRows
open MatrixSOSEffectiveCertificate
open HaltingGroupWitness (Word value value_nil value_append value_wordInverse wordInverse)
open PrimitiveGaussianCodes (RatCode ratValue)
open scoped ComplexGroupAlgebraStar BigOperators Matrix Matrix.Norms.Frobenius ComplexOrder

variable {I G : Type} [Group G]

theorem value_surjective (gen : I → G) (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Function.Surjective (value gen) := by
  intro x
  have hx : x ∈ Subgroup.closure (Set.range gen) := by rw [hgen]; trivial
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨[(i, false)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u ++ v, by simp [hu, hv]⟩
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    exact ⟨wordInverse w, by rw [value_wordInverse, hw]⟩

def eqOfWordProblem (decideIdentity : Word I → Bool) (u v : Word I) : Bool :=
  decideIdentity (u ++ wordInverse v)

theorem eqOfWordProblem_spec (gen : I → G) (decideIdentity : Word I → Bool)
    (hdec : ∀ w, decideIdentity w = true ↔ value gen w = 1) (u v : Word I) :
    eqOfWordProblem decideIdentity u v = true ↔ value gen u = value gen v := by
  rw [eqOfWordProblem, hdec, value_append, value_wordInverse, mul_inv_eq_one]

theorem interpret_monomial (gen : I → G) (w : Word I) :
    interpret (value gen) (monomial w) = ofGroup (value gen w) := by
  simp [monomial, ofGroup, MonoidAlgebra.of_apply]

theorem interpret_rawDefect (gen : I → G) (w : Word I) :
    interpret (value gen) (rawDefect w) = (defect (value gen w)).val := by
  rw [rawDefect, interpret_mul _ List.append (value_append gen),
    interpret_star _ _ (value_wordInverse gen), interpret_append, interpret_neg,
    interpret_monomial, interpret_monomial, value_nil, map_one, ← sub_eq_add_neg]
  rfl

private theorem interpret_energy (gen : I → G)
    (S : List (Word I)) :
    interpret (value gen) (S.flatMap rawDefect) =
      (S.map fun w => (defect (value gen w)).val).sum := by
  induction S with
  | nil => rfl
  | cons w S ih => simp [interpret_rawDefect, ih]

theorem interpret_rawCandidate (gen : I → G)
    (S : List (Word I)) (w : Word I) (C β : PrimitiveGaussianCodes.RatCode) :
    interpret (value gen) (rawCandidate S w C β) =
      (candidate (fun j : Fin S.length => value gen (S.get j)) (value gen w)
        (ratValue C : ℝ) (ratValue β : ℝ)).val := by
  have half : PrimitiveGaussianCodes.ratValue (1, 0, 1) = 1 / 2 := by
    norm_num [PrimitiveGaussianCodes.ratValue, PrimitiveGaussianCodes.denominator]
  rw [rawCandidate, interpret_append, interpret_append, interpret_scale, interpret_energy,
    interpret_neg, interpret_rawDefect, interpret_scale, PrimitiveGaussianCodes.ratValue_mul,
    half, interpret_monomial, value_nil, map_one]
  simp only [candidate, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.coe_sum, identity, ← sub_eq_add_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  simp only [mul_one_div, List.get_eq_getElem]


/-- The uniform finite-set displacement bound used by the GNS proof. -/
def DisplacementBound (gen : I → G) (S : List (Word I)) (w : Word I) (C : RatCode) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
      ‖π (value gen w) ξ - ξ‖ ^ 2 ≤ (ratValue C : ℝ) *
        ∑ j : Fin S.length, ‖π (value gen (S.get j)) ξ - ξ‖ ^ 2

theorem rawCandidate_has_certificate (gen : I → G)
    (S : List (Word I)) (w : Word I) (C β : RatCode)
    (hβ : 0 < ratValue β) (h : DisplacementBound gen S w C) :
    RationalSOS (interpret (value gen) (rawCandidate S w C β)) := by
  rw [interpret_rawCandidate]
  exact candidate_rationalSOS_of_bound _ _ _ _ hβ h

theorem exists_accepted (gen : I → G) (hgen : Function.Surjective (value gen))
    (eq : Word I → Word I → Bool) (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (S : List (Word I)) (w : Word I) (C β : RatCode)
    (hβ : 0 < ratValue β) (h : DisplacementBound gen S w C) :
    ∃ c, accepts eq List.append wordInverse (rawCandidate S w C β) c = true :=
  RationalSOSWordSearch.exists_accepted (value gen) hgen eq List.append wordInverse he
    (value_append gen) (value_wordInverse gen) _
    (rawCandidate_has_certificate gen S w C β hβ h)

variable [Encodable I]

/-- Actual finite true-relator list and positive rational tolerance. -/
def compile (gen : I → G) (hgen : Function.Surjective (value gen))
    (eq : Word I → Word I → Bool) (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (S : List (Word I)) (w : Word I) (C β : RatCode)
    (hβ : 0 < ratValue β) (h : DisplacementBound gen S w C) :
    List (Word I) × RatCode :=
  let c := find eq List.append wordInverse (rawCandidate S w C β)
    (exists_accepted gen hgen eq he S w C β hβ h)
  let p := difference (rawCandidate S w C β) c
  (tests eq p, toleranceCode β p)

theorem compile_true (gen : I → G) (hgen : Function.Surjective (value gen))
    (eq : Word I → Word I → Bool) (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (S : List (Word I)) (w : Word I) (C β : RatCode)
    (hβ : 0 < ratValue β) (h : DisplacementBound gen S w C) :
    ∀ r ∈ (compile gen hgen eq he S w C β hβ h).1, value gen r = 1 :=
  fun _ hr => tests_true gen eq he _ hr

theorem compile_positive (gen : I → G) (hgen : Function.Surjective (value gen))
    (eq : Word I → Word I → Bool) (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (S : List (Word I)) (w : Word I) (C β : RatCode)
    (hβ : 0 < ratValue β) (h : DisplacementBound gen S w C) :
    0 < ratValue (compile gen hgen eq he S w C β hβ h).2 := by
  dsimp [compile]
  rw [toleranceCode_spec]
  exact rationalTolerance_pos hβ _

theorem compile_bound (gen : I → G) (hgen : Function.Surjective (value gen))
    (eq : Word I → Word I → Bool) (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (S : List (Word I)) (w : Word I) (C β : RatCode)
    (hβ : 0 < ratValue β) (h : DisplacementBound gen S w C)
    {m : Type} [Fintype m] [DecidableEq m]
    (U : I → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (htest : ∀ r ∈ (compile gen hgen eq he S w C β hβ h).1,
      hsDistance (value U r) 1 ≤ (ratValue (compile gen hgen eq he S w C β hβ h).2 : ℝ)) :
    commutatorNorm (value U w) X ^ 2 ≤
      (ratValue C : ℝ) * (∑ j : Fin S.length, commutatorNorm (value U (S.get j)) X ^ 2) +
        (ratValue β : ℝ) := by
  apply effective_bound gen eq he S w C β
    (find eq List.append wordInverse (rawCandidate S w C β)
      (exists_accepted gen hgen eq he S w C β hβ h))
    _ hβ U X hl hr htest
  exact find_spec _ _ _ _ _

end Papers.LowTotalDegree.BCSHalting.AbstractSOSCompiler
