module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantTrace
public import Papers.LowTotalDegree.BCSHalting.WeightedUniformSmoothing
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic

/-! The actual completed weighted tracial Hilbert space and bounded test
lift with the exact norm and distance limits used by weighted smoothing. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset UniformSpace WeightedUniformSmoothing WeightedCutHilbert
open scoped BigOperators Topology InnerProductSpace

variable {X : ℕ → Type} [∀ i, Fintype (X i)]

def Dense (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
    (_hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ) := Quot μ hμ ω

variable (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
variable (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

instance denseAddGroup : AddCommGroup (Dense μ hμ hSum ω) :=
  inferInstanceAs (AddCommGroup (Quot μ hμ ω))

instance denseModule : Module ℂ (Dense μ hμ hSum ω) :=
  inferInstanceAs (Module ℂ (Quot μ hμ ω))

instance denseCore : InnerProductSpace.Core ℂ (Dense μ hμ hSum ω) :=
  innerCore μ hμ hSum ω

instance denseNorm : NormedAddCommGroup (Dense μ hμ hSum ω) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := Dense μ hμ hSum ω)

instance denseInner : InnerProductSpace ℂ (Dense μ hμ hSum ω) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (Dense μ hμ hSum ω))

abbrev L2 := Completion (Dense μ hμ hSum ω)

def denseClass (f : BoundedSeq X) : Dense μ hμ hSum ω := mkClass μ hμ ω f

/-- The exact class of a bounded sequence in the completed Hilbert space. -/
def completeClass (f : BoundedSeq X) : L2 μ hμ hSum ω :=
  Completion.coe' (denseClass μ hμ hSum ω f)

theorem norm_completeClass_limit (f : BoundedSeq X) :
    Tendsto (fun i => Real.sqrt (massSq (μ i) (f.val i))) ω
      (𝓝 ‖completeClass μ hμ hSum ω f‖) := by
  have h := (square_limit μ hμ hSum ω f).sqrt
  rw [completeClass, Completion.norm_coe]
  exact h

theorem completeClass_sub (f g : BoundedSeq X) :
    completeClass μ hμ hSum ω (f - g) =
      completeClass μ hμ hSum ω f - completeClass μ hμ hSum ω g := by
  unfold completeClass
  rw [← Completion.coe_sub]
  have h : denseClass μ hμ hSum ω (f - g) =
      denseClass μ hμ hSum ω f - denseClass μ hμ hSum ω g :=
    (mkClass μ hμ ω).map_sub f g
  exact congrArg (fun x : Dense μ hμ hSum ω => Completion.coe' x) h

def complexTests (f : ∀ i, Test (X := X) i) : BoundedSeq X :=
  ⟨fun i x => (f i).val x, ⟨1, fun i x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (f i).property x⟩⟩

def weightedTestLift (f : ∀ i, Test (X := X) i) : L2 μ hμ hSum ω :=
  completeClass μ hμ hSum ω (complexTests f)

theorem complex_massSq_real {i : ℕ} (ν : X i → ℝ) (hν : ∀ x, 0 ≤ ν x) (f : X i → ℝ) :
    massSq ν (fun x => (f x : ℂ)) = ‖measureVector ν f‖ ^ 2 := by
  rw [measureVector_norm_sq ν f hν, massSq]
  exact sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem weightedTestLift_bound (f : ∀ i, Test (X := X) i) :
    ‖weightedTestLift μ hμ hSum ω f‖ ≤ 1 := by
  apply le_of_tendsto (norm_completeClass_limit μ hμ hSum ω (complexTests f))
  apply Eventually.of_forall
  intro i
  have hsq : massSq (μ i) ((complexTests f).val i) ≤ 1 := by
    calc
      _ ≤ ∑ x, μ i x * 1 := by
        refine sum_le_sum fun x _ => ?_
        apply mul_le_mul_of_nonneg_left _ (hμ i x)
        change ‖((f i).val x : ℂ)‖ ^ 2 ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) ((f i).property x) 2
      _ = 1 := by simp only [mul_one, hSum]
  exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one

theorem weightedTestLift_distance (f g : ∀ i, Test (X := X) i) :
    Tendsto (fun i => ‖measureVector (μ i) ((f i).val - (g i).val)‖) ω
      (𝓝 ‖weightedTestLift μ hμ hSum ω f - weightedTestLift μ hμ hSum ω g‖) := by
  have h := norm_completeClass_limit μ hμ hSum ω (complexTests f - complexTests g)
  rw [completeClass_sub μ hμ hSum ω] at h
  apply h.congr'
  apply Eventually.of_forall
  intro i
  have he : ((complexTests f - complexTests g).val i) =
      fun x => (((f i).val x - (g i).val x : ℝ) : ℂ) := by
    funext x
    exact (Complex.ofReal_sub _ _).symm
  change Real.sqrt (massSq (μ i) ((complexTests f - complexTests g).val i)) =
    ‖measureVector (μ i) ((f i).val - (g i).val)‖
  rw [he, complex_massSq_real (μ i) (hμ i), Real.sqrt_sq (norm_nonneg _)]
  rfl

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
