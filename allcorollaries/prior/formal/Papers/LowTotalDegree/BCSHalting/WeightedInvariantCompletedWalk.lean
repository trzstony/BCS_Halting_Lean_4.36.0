module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantWalk
public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantCompletion
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-! The bounded weighted Markov walk extends to the actual
complex Hilbert completion and intertwines finite powers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter UniformSpace
open scoped BigOperators Topology InnerProductSpace

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
variable (hPos : ∀ i x, 0 < μ i x) (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

theorem walkSeq_add (f g : BoundedSeq X) :
    walkSeq μ w hW hPos (f + g) = walkSeq μ w hW hPos f + walkSeq μ w hW hPos g :=
  Subtype.ext (funext fun i => funext fun x =>
    weightedTrace_add (transition (μ i) (w i) x) (f.val i) (g.val i))

theorem walkSeq_smul (c : ℂ) (f : BoundedSeq X) :
    walkSeq μ w hW hPos (c • f) = c • walkSeq μ w hW hPos f :=
  Subtype.ext (funext fun i => funext fun x =>
    weightedTrace_smul (transition (μ i) (w i) x) (f.val i) c)

/-- The induced linear map of the exact dense weighted quotient. -/
def denseWalkLinear : Dense μ hW.mass_nonneg hSum ω →ₗ[ℂ] Dense μ hW.mass_nonneg hSum ω where
  toFun := quotientWalk μ w hW hPos ω
  map_add' a b := by
    induction a using Quotient.inductionOn' with
    | _ f =>
      induction b using Quotient.inductionOn' with
      | _ g =>
        change mkClass μ hW.mass_nonneg ω (walkSeq μ w hW hPos (f + g)) =
          mkClass μ hW.mass_nonneg ω (walkSeq μ w hW hPos f) +
            mkClass μ hW.mass_nonneg ω (walkSeq μ w hW hPos g)
        rw [walkSeq_add μ w hW hPos, map_add]
  map_smul' c a := by
    induction a using Quotient.inductionOn' with
    | _ f =>
      change mkClass μ hW.mass_nonneg ω (walkSeq μ w hW hPos (c • f)) =
        mkClass μ hW.mass_nonneg ω (c • walkSeq μ w hW hPos f)
      rw [walkSeq_smul μ w hW hPos]

theorem denseWalk_norm_le (a : Dense μ hW.mass_nonneg hSum ω) :
    ‖denseWalkLinear μ w hW hPos hSum ω a‖ ≤ ‖a‖ := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    let g := walkSeq μ w hW hPos f
    have hG := norm_completeClass_limit μ hW.mass_nonneg hSum ω g
    have hF := norm_completeClass_limit μ hW.mass_nonneg hSum ω f
    have hi := le_of_tendsto_of_tendsto hG hF
      (Eventually.of_forall fun i => Real.sqrt_le_sqrt
        (rowAverage_l2_contraction (μ i) (w i) (f.val i) (hPos i)
          (hW.edge_nonneg i) (hW.row_sum i) (hW.symmetric i)))
    change ‖denseClass μ hW.mass_nonneg hSum ω g‖ ≤ ‖denseClass μ hW.mass_nonneg hSum ω f‖
    simpa only [completeClass, Completion.norm_coe] using hi

def denseWalk : Dense μ hW.mass_nonneg hSum ω →L[ℂ] Dense μ hW.mass_nonneg hSum ω :=
  (denseWalkLinear μ w hW hPos hSum ω).mkContinuous 1
    (fun a => (denseWalk_norm_le μ w hW hPos hSum ω a).trans_eq (one_mul _).symm)

/-- Bounded extension to the actual weighted Hilbert completion. -/
def completedWalk : L2 μ hW.mass_nonneg hSum ω →L[ℂ] L2 μ hW.mass_nonneg hSum ω :=
  (denseWalk μ w hW hPos hSum ω).completion

theorem completedWalk_class (f : BoundedSeq X) :
    completedWalk μ w hW hPos hSum ω (completeClass μ hW.mass_nonneg hSum ω f) =
      completeClass μ hW.mass_nonneg hSum ω (walkSeq μ w hW hPos f) :=
  (denseWalk μ w hW hPos hSum ω).completion_apply_coe _

theorem completedWalk_class_pow (j : ℕ) (f : BoundedSeq X) :
    (completedWalk μ w hW hPos hSum ω ^ j) (completeClass μ hW.mass_nonneg hSum ω f) =
      completeClass μ hW.mass_nonneg hSum ω ((walkSeq μ w hW hPos)^[j] f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, completedWalk_class,
      Function.iterate_succ_apply']

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
