module

public import Papers.LowTotalDegree.BCSHalting.TracialLimitFunctional
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic

/-! The faithful ultralimit trace supplies the Hilbert-space inner
product used for tracial actions. This is the algebraic pre-Hilbert
space; completion and analytic commutant internality are separate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialHilbertCore

open Matrix Filter Topology TracialMatrixQuotient TracialLimitFunctional TracialQuotientStar
open scoped Matrix.Norms.Frobenius

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

def boundedAlgebra : Subalgebra ℂ (Seqs dim) where
  __ := boundedRing dim
  algebraMap_mem' c := by
    refine ⟨‖c‖, norm_nonneg _, fun i X => ?_⟩
    change ‖algebraMap ℂ (M dim i) c * X‖ ≤ _ ∧ ‖X * algebraMap ℂ (M dim i) c‖ ≤ _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, norm_smul]
    exact ⟨le_rfl, le_rfl⟩

instance : Algebra ℂ (BSeq dim) := inferInstanceAs (Algebra ℂ (boundedAlgebra dim))

instance quotientAlgebra (l : Filter ι) : Algebra ℂ (RingQuotient dim l) :=
  Ideal.Quotient.algebra ℂ (I := nullIdeal dim l)

instance : StarModule ℂ (BSeq dim) where
  star_smul c A := Subtype.ext (funext fun i => Matrix.conjTranspose_smul c (A.val i))

theorem star_smul_quotient (c : ℂ) (a : RingQuotient dim Ω) :
    star (c • a) = star c • star a := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    change q dim Ω (star (c • A)) = q dim Ω (star c • star A)
    rw [star_smul]

set_option maxHeartbeats 600000 in
-- The two complex module structures come from the bounded ring and its ideal quotient.
theorem trace_smul (c : ℂ) (a : RingQuotient dim Ω) :
    traceFun dim Ω (c • a) = c * traceFun dim Ω a := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    change seqTrace dim Ω (c • A) = c * seqTrace dim Ω A
    apply tendsto_nhds_unique (tendsto_seqTrace dim Ω (c • A))
    apply (tendsto_const_nhds.mul (tendsto_seqTrace dim Ω A)).congr'
    apply Eventually.of_forall
    intro i
    change c * TracialCoordinateTrace.τ dim i (A.val i) =
      TracialCoordinateTrace.τ dim i (c • A.val i)
    simp only [TracialCoordinateTrace.τ, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem trace_star (a : RingQuotient dim Ω) :
    traceFun dim Ω (star a) = star (traceFun dim Ω a) := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    change seqTrace dim Ω (star A) = star (seqTrace dim Ω A)
    apply tendsto_nhds_unique (tendsto_seqTrace dim Ω (star A))
    apply ((tendsto_seqTrace dim Ω A).star).congr'
    exact Eventually.of_forall fun i =>
      (TracialCoordinateTrace.τ_conjTranspose dim i (A.val i)).symm

def traceLinear : RingQuotient dim Ω →ₗ[ℂ] ℂ where
  toFun := traceFun dim Ω
  map_add' := TracialLimitFunctional.trace_add dim Ω
  map_smul' := trace_smul dim Ω

set_option synthInstance.maxHeartbeats 120000 in
-- Typeclass search must resolve scalars through the noncommutative quotient.
set_option maxHeartbeats 1000000 in
-- Synthesizing the scalar structure through the noncommutative quotient is expensive.
/-- The positive definite normalized tracial inner product. Its
completion can serve as the L² implementation of the tracial limit. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ (RingQuotient dim Ω) where
  inner a b := traceFun dim Ω (star a * b)
  conj_inner_symm a b := by
    change star (traceFun dim Ω (star b * a)) = traceFun dim Ω (star a * b)
    rw [← trace_star, star_mul, star_star]
  re_inner_nonneg := trace_positive dim Ω
  add_left a b c := by rw [star_add, add_mul, TracialLimitFunctional.trace_add]
  smul_left a b z := by
    change traceFun dim Ω (star (z • a) * b) =
      star z * traceFun dim Ω (star a * b)
    rw [star_smul_quotient, smul_mul_assoc, trace_smul]
  definite a h := trace_faithful dim Ω a (by rw [h]; rfl)

end Papers.LowTotalDegree.BCSHalting.TracialHilbertCore
