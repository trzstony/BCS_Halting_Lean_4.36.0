import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSelectedBlockLimit
import CenterPartition
import Papers.LowTotalDegree.BCSHalting.CenterPartitionSupport

set_option autoImplicit false
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

/-! Consume the already established actual center-walk partition without
a second walk, gap assumption, or block-selection step. Empty fibers
are dropped only from the list of candidate matrix corners. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests

open Filter Finset Matrix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests
open CenterSignRounding CenterPartitionSupport UniformWordProjections
open HaltingGroupWitness (value)

noncomputable section

variable {J n K : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype K] [DecidableEq K]

omit [Nonempty n] [Fintype K] in
theorem projection_mass_actual (A : Atoms J n) (label : J → K) (k : K) :
    mass (projection A label k) =
      WeightedAlmostErgodic.cutMass (CenterMarkovNormalized.μ A)
        (WeightedPartitionVarianceSum.bits label k) := by
  unfold mass projection CenterMarkovBoundary.cutProj
  rw [trace_form, Finset.sum_div]
  unfold WeightedAlmostErgodic.cutMass
  apply Finset.sum_congr rfl
  intro j _
  change weight A j * WeightedCutHilbert.indicator (CenterPartitionSupport.bits label k) j /
    (Fintype.card n : ℝ) = _
  have he : CenterPartitionSupport.bits label k j = WeightedPartitionVarianceSum.bits label k j := rfl
  rw [WeightedCutHilbert.indicator, he]
  cases WeightedPartitionVarianceSum.bits label k j <;>
    simp [CenterMarkovNormalized.μ]

section Actual

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
  {S₀ : ℕ → Type} [∀ i, Fintype (S₀ i)] [∀ i, Nonempty (S₀ i)]
  (A : ∀ i, Atoms (J₀ i) (Fin (dim i)))
  (P : ∀ i, S₀ i → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
  (hA : ∀ i j, (A i).p j ≠ 0) (ω : Ultrafilter ℕ) {κ : ℝ}

abbrev ActualCenterConclusion :=
  WeightedInvariant.ExpandingPartitionConclusion
    (fun i => CenterMarkovNormalized.μ (A i)) (fun i => CenterMarkovNormalized.w (A i) (P i))
    (HaltingLCS.CenterWalk.walkReversible A P)
    (fun i => HaltingLCS.CenterWalk.mass_positive (A i) (hA i)) ω κ

variable (D : ActualCenterConclusion A P hA ω (κ := κ))

abbrev FullLabel (i : ℕ) := Option (Fin (D.blocks i).length)

def fullProjection (i : ℕ) (k : FullLabel A P hA ω D i) :
    Matrix (Fin (dim i)) (Fin (dim i)) ℂ :=
  projection (A i) (D.label i) k

abbrev LiveLabel (i : ℕ) := { k : FullLabel A P hA ω D i // fullProjection A P hA ω D i k ≠ 0 }

instance liveFintype (i : ℕ) : Fintype (LiveLabel A P hA ω D i) := by
  classical
  infer_instance

instance liveNonempty (i : ℕ) : Nonempty (LiveLabel A P hA ω D i) := by
  classical
  have hp : Partition (fullProjection A P hA ω D i) := partition (A i) (D.label i)
  by_contra hn
  have hz (y : FullLabel A P hA ω D i) : fullProjection A P hA ω D i y = 0 := by
    by_contra h
    exact hn ⟨⟨y,h⟩⟩
  exact zero_ne_one ((Finset.sum_eq_zero fun y _ => hz y).symm.trans hp.sum_eq)

def liveProjection (i : ℕ) (k : LiveLabel A P hA ω D i) :
    Matrix (Fin (dim i)) (Fin (dim i)) ℂ :=
  fullProjection A P hA ω D i k.val

theorem livePartition (i : ℕ) : Partition (liveProjection A P hA ω D i) := by
  classical
  exact restrictPartition (fullProjection A P hA ω D i) (partition (A i) (D.label i))

def liveExceptional (i : ℕ) : Finset (LiveLabel A P hA ω D i) := by
  classical
  exact Finset.univ.filter fun k => k.val = none

def actualBoundary (i : ℕ) (k : FullLabel A P hA ω D i) : ℝ :=
  WeightedCutBoundary.boundary (CenterMarkovNormalized.w (A i) (P i))
    (WeightedPartitionVarianceSum.bits (D.label i) k)

theorem actualBoundary_nonneg (i : ℕ) (k : FullLabel A P hA ω D i) :
    0 ≤ actualBoundary A P hA ω D i k := by
  unfold actualBoundary WeightedCutBoundary.boundary
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro l _
  split
  · exact CenterMarkovNormalized.w_nonneg (A i) (P i) j l
  · exact le_rfl

theorem liveBoundary_null :
    Tendsto (fun i => ∑ k : LiveLabel A P hA ω D i, actualBoundary A P hA ω D i k.val) ω (𝓝 0) := by
  classical
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds D.boundary_null
    (fun i => Finset.sum_nonneg fun k _ => actualBoundary_nonneg A P hA ω D i k.val)
  intro i
  change (∑ k : LiveLabel A P hA ω D i, actualBoundary A P hA ω D i k.val) ≤
    ∑ k : FullLabel A P hA ω D i, actualBoundary A P hA ω D i k
  rw [← Finset.sum_subtype (Finset.univ.filter fun y => fullProjection A P hA ω D i y ≠ 0)
    (by simp) (actualBoundary A P hA ω D i)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => actualBoundary_nonneg A P hA ω D i k)

theorem liveExceptional_null :
    Tendsto (fun i => WeightedCutGreedy.mass
      (fun k => mass (liveProjection A P hA ω D i k)) (liveExceptional A P hA ω D i)) ω (𝓝 0) := by
  classical
  apply D.exceptional_null.congr'
  apply Eventually.of_forall
  intro i
  let f (k : FullLabel A P hA ω D i) : ℝ :=
    if k = none then mass (fullProjection A P hA ω D i k) else 0
  have he :
      (WeightedCutGreedy.mass (fun k => mass (liveProjection A P hA ω D i k))
        (liveExceptional A P hA ω D i)) = ∑ k : LiveLabel A P hA ω D i, f k.val := by
    rw [liveExceptional, WeightedCutGreedy.mass, Finset.sum_filter]
    rfl
  change WeightedAlmostErgodic.cutMass (CenterMarkovNormalized.μ (A i))
    (WeightedPartitionVarianceSum.bits (D.label i) none) =
    WeightedCutGreedy.mass (fun k => mass (liveProjection A P hA ω D i k))
      (liveExceptional A P hA ω D i)
  rw [he, CenterPartitionSupport.sum_live _ f]
  · rw [Finset.sum_eq_single (none : FullLabel A P hA ω D i)]
    · simp [f, fullProjection, projection_mass_actual]
    · intro k _ hk
      simp [f, hk]
    · simp
  · intro k hk
    simp [f, hk, mass]

variable (T : Spec) (r : ℕ) (hr : 4 < r)

/-- The same actual center partition supplies one selected corner even
when the input tile sets, markers, coefficient spaces and exact sample
laws vary with the precision index. -/
theorem choose_actual_center_block_varying (tiles : ℕ → Spec)
    (mark : ∀ i, Mark (tiles i))
    (U : ∀ i, Names (tiles i) r hr → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (extra : ∀ i, LiveLabel A P hA ω D i → ℝ) (he : ∀ i k, 0 ≤ extra i k)
    (hLiteral : Tendsto (fun i => literalGlobalBudget (tiles i) r hr (U i)) ω (𝓝 0))
    (hExtra : Tendsto (fun i => ∑ k, mass (liveProjection A P hA ω D i k) * extra i k) ω (𝓝 0))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ ω (𝓝 0))
    (hW : ∀ᶠ i in (ω : Filter ℕ), 1 / 4 - ζ i ≤
      markerGlobal (value (U i) (markerWord (tiles i) r hr (mark i)))) :
    ∃ chosen : ∀ i, LiveLabel A P hA ω D i,
      (∀ᶠ i in (ω : Filter ℕ), (chosen i).val ≠ none ∧
        1 / 8 ≤ markerAt (liveProjection A P hA ω D i (chosen i))
          (value (U i) (markerWord (tiles i) r hr (mark i))) ∧
        WeightedCutIteration.Expands (CenterMarkovNormalized.μ (A i))
          (fun S => WeightedCutBoundary.boundary (CenterMarkovNormalized.w (A i) (P i))
            (WeightedCutGlobal.cutBits S)) (κ / 64) (WeightedPartitionFixed.fiber (D.label i) (chosen i).val)) ∧
      Tendsto (fun i => actualBoundary A P hA ω D i (chosen i).val /
        WeightedAlmostErgodic.cutMass (CenterMarkovNormalized.μ (A i))
          (WeightedPartitionVarianceSum.bits (D.label i) (chosen i).val)) ω (𝓝 0) ∧
      Tendsto (fun i => literalCornerBudget (tiles i) r hr (U i)
        (liveProjection A P hA ω D i (chosen i))) ω (𝓝 0) ∧
      (∀ p : Chain r hr, Tendsto (fun i => chainCornerBudget (tiles i) r hr (U i)
        (liveProjection A P hA ω D i (chosen i)) p) ω (𝓝 0)) ∧
      Tendsto (fun i => extra i (chosen i)) ω (𝓝 0) := by
  classical
  obtain ⟨chosen,hgood,_,hBoundary,hLiteral',hChain,hExtra'⟩ := choose_actual_stable_blocks_varying
    r hr (ω : Filter ℕ) tiles mark U (liveProjection A P hA ω D) (livePartition A P hA ω D)
    (fun _ k => k.property) (liveExceptional A P hA ω D)
    (fun i k => actualBoundary A P hA ω D i k.val) extra
    (fun i k => actualBoundary_nonneg A P hA ω D i k.val) he
    (liveBoundary_null A P hA ω D) hLiteral hExtra (liveExceptional_null A P hA ω D)
    ζ hζ hW (fun i k => WeightedCutIteration.Expands (CenterMarkovNormalized.μ (A i))
        (fun S => WeightedCutBoundary.boundary (CenterMarkovNormalized.w (A i) (P i))
          (WeightedCutGlobal.cutBits S)) (κ / 64) (WeightedPartitionFixed.fiber (D.label i) k.val))
    (Eventually.of_forall fun i k hk => D.expands i k.val (by simpa [liveExceptional] using hk))
  refine ⟨chosen, hgood.mono (fun i hi => ⟨by simpa [liveExceptional] using hi.1,hi.2⟩),
    ?_,hLiteral',hChain,hExtra'⟩
  exact hBoundary.congr' (Eventually.of_forall fun i => by
    rw [liveProjection, fullProjection, projection_mass_actual])

/-- With the kernel partition already supplied, retain an eventual
nonexceptional expanding live fiber and obtain a vanishing boundary
ratio and the actual literal column errors in that identical corner. -/
theorem choose_actual_center_block (mark : Mark T)
    (U : ∀ i, Names T r hr → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (extra : ∀ i, LiveLabel A P hA ω D i → ℝ) (he : ∀ i k, 0 ≤ extra i k)
    (hLiteral : Tendsto (fun i => literalGlobalBudget T r hr (U i)) ω (𝓝 0))
    (hExtra : Tendsto (fun i => ∑ k, mass (liveProjection A P hA ω D i k) * extra i k) ω (𝓝 0))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ ω (𝓝 0))
    (hW : ∀ᶠ i in (ω : Filter ℕ), 1 / 4 - ζ i ≤
      markerGlobal (value (U i) (markerWord T r hr mark))) :
    ∃ chosen : ∀ i, LiveLabel A P hA ω D i,
      (∀ᶠ i in (ω : Filter ℕ), (chosen i).val ≠ none ∧
        1 / 8 ≤ markerAt (liveProjection A P hA ω D i (chosen i))
          (value (U i) (markerWord T r hr mark)) ∧
        WeightedCutIteration.Expands (CenterMarkovNormalized.μ (A i))
          (fun S => WeightedCutBoundary.boundary (CenterMarkovNormalized.w (A i) (P i))
            (WeightedCutGlobal.cutBits S)) (κ / 64) (WeightedPartitionFixed.fiber (D.label i) (chosen i).val)) ∧
      Tendsto (fun i => actualBoundary A P hA ω D i (chosen i).val /
        WeightedAlmostErgodic.cutMass (CenterMarkovNormalized.μ (A i))
          (WeightedPartitionVarianceSum.bits (D.label i) (chosen i).val)) ω (𝓝 0) ∧
      Tendsto (fun i => literalCornerBudget T r hr (U i)
        (liveProjection A P hA ω D i (chosen i))) ω (𝓝 0) ∧
      (∀ p : Chain r hr, Tendsto (fun i => chainCornerBudget T r hr (U i)
        (liveProjection A P hA ω D i (chosen i)) p) ω (𝓝 0)) ∧
      Tendsto (fun i => extra i (chosen i)) ω (𝓝 0) :=
  choose_actual_center_block_varying A P hA ω D r hr (fun _ => T) (fun _ => mark)
    U extra he hLiteral hExtra ζ hζ hW


end Actual

end
end HaltingLCS.QuadraticSelected
