import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSelectedBlock
import Papers.LowTotalDegree.BCSHalting.FilteredComponentChoice

set_option autoImplicit false
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

/-! Select only once along the precision filter. The actual center walk
can supply the external boundary and the stability property of its
nonexceptional blocks; this interface does not replace or renormalize it. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests

open Matrix Finset Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests
open UniformWordProjections
open HaltingGroupWitness (value)

noncomputable section

variable (T : Spec) (r : ℕ) (hr : 4 < r)
variable (l : Filter ℕ) {d : ℕ → ℕ} {Y : ℕ → Type}
variable [∀ i, Nonempty (Fin (d i))] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

local notation "M" i => Matrix (Fin (d i)) (Fin (d i)) ℂ

/-- The literal law at coordinate i is allowed to use a different tile
alphabet, row registry, coefficient space and marker from every other
coordinate. The chain type, and therefore the multiplier in the global
bound, depends only on the fixed geometry. -/
theorem choose_actual_stable_blocks_varying (tiles : ℕ → Spec)
    (mark : ∀ i, Mark (tiles i))
    (U : ∀ i, Names (tiles i) r hr → unitary (M i))
    (q : ∀ i, Y i → M i) (hq : ∀ i, Partition (q i)) (hn : ∀ i y, q i y ≠ 0)
    (exceptional : ∀ i, Finset (Y i))
    (boundary extra : ∀ i, Y i → ℝ)
    (hb : ∀ i y, 0 ≤ boundary i y) (he : ∀ i y, 0 ≤ extra i y)
    (hBoundary : Tendsto (fun i => ∑ y, boundary i y) l (𝓝 0))
    (hLiteral : Tendsto (fun i => literalGlobalBudget (tiles i) r hr (U i)) l (𝓝 0))
    (hExtra : Tendsto (fun i => ∑ y, mass (q i y) * extra i y) l (𝓝 0))
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (q i y)) (exceptional i)) l (𝓝 0))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hW : ∀ᶠ i in l, 1 / 4 - ζ i ≤ markerGlobal (value (U i) (markerWord (tiles i) r hr (mark i))))
    (stable : ∀ i, Y i → Prop) (hStable : ∀ᶠ i in l, ∀ y, y ∉ exceptional i → stable i y) :
    ∃ chosen : ∀ i, Y i,
      (∀ᶠ i in l, chosen i ∉ exceptional i ∧
        1 / 8 ≤ markerAt (q i (chosen i)) (value (U i) (markerWord (tiles i) r hr (mark i))) ∧
        stable i (chosen i)) ∧
      Tendsto (fun i => fullBlockBudget (tiles i) r hr (U i) (q i (chosen i))
        (boundary i (chosen i)) (extra i (chosen i))) l (𝓝 0) ∧
      Tendsto (fun i => boundary i (chosen i) / mass (q i (chosen i))) l (𝓝 0) ∧
      Tendsto (fun i => literalCornerBudget (tiles i) r hr (U i) (q i (chosen i))) l (𝓝 0) ∧
      (∀ p : Chain r hr,
        Tendsto (fun i => chainCornerBudget (tiles i) r hr (U i) (q i (chosen i)) p) l (𝓝 0)) ∧
      Tendsto (fun i => extra i (chosen i)) l (𝓝 0) := by
  classical
  let μ (i : ℕ) (y : Y i) := mass (q i y)
  let W (i : ℕ) := value (U i) (markerWord (tiles i) r hr (mark i))
  let loss (i : ℕ) (y : Y i) := markerAt (q i y) (W i)
  let E (i : ℕ) (y : Y i) :=
    fullBlockBudget (tiles i) r hr (U i) (q i y) (boundary i y) (extra i y)
  have hμ (i : ℕ) (y : Y i) : 0 ≤ μ i y := (partition_mass_pos (hq i) y (hn i y)).le
  have hSum (i : ℕ) : ∑ y, μ i y = 1 := partition_mass_sum (hq i)
  have hE0 (i : ℕ) (y : Y i) : 0 ≤ E i y :=
    fullBlockBudget_nonneg (tiles i) r hr _ _ (hμ i y) _ _ (hb i y) (he i y)
  have hW' : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, μ i y * loss i y := by
    filter_upwards [hW] with i hi
    rw [marker_decomposition (q i) (hq i) (hn i) (W i)]
    exact hi
  have hG : Tendsto (fun i => fullGlobalBudget (tiles i) r hr (U i) (q i) (boundary i) (extra i)) l (𝓝 0) := by
    simpa only [fullGlobalBudget, mul_zero, add_zero] using
      (hBoundary.add (hLiteral.const_mul (1 + 5 * (Fintype.card (Chain r hr) : ℝ) ^ 2))).add hExtra
  have hLoc : Tendsto (fun i => ∑ y, μ i y * E i y) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
      (fun i => Finset.sum_nonneg fun y _ => mul_nonneg (hμ i y) (hE0 i y))
      (fun i => weighted_fullBlockBudget (tiles i) r hr (U i) (q i) (hq i) (hn i) (boundary i) (extra i))
  obtain ⟨chosen,hchosen,hcost⟩ := FilteredComponentChoice.choose_component l Y μ loss E
    exceptional hμ hSum (fun i y => markerAt_le_four (q i y) (hn i y) (W i))
    hE0 ζ hζ hW' hEx hLoc
  have hStable' : ∀ᶠ i in l, chosen i ∉ exceptional i ∧ 1 / 8 ≤ loss i (chosen i) ∧ stable i (chosen i) := by
    filter_upwards [hchosen,hStable] with i hi hs
    exact ⟨hi.1,hi.2,hs _ hi.1⟩
  refine ⟨chosen,hStable',hcost,?_⟩
  have hb₀ (i : ℕ) : 0 ≤ boundary i (chosen i) / μ i (chosen i) :=
    div_nonneg (hb i _) (hμ i _)
  have hl₀ (i : ℕ) : 0 ≤ literalCornerBudget (tiles i) r hr (U i) (q i (chosen i)) :=
    literalCornerBudget_nonneg (tiles i) r hr _ _
  have hc₀ (i : ℕ) (p : Chain r hr) :
      0 ≤ chainCornerBudget (tiles i) r hr (U i) (q i (chosen i)) p :=
    chainCornerBudget_nonneg (tiles i) r hr _ _ _
  have hs₀ (i : ℕ) : 0 ≤ ∑ p : Chain r hr, chainCornerBudget (tiles i) r hr (U i) (q i (chosen i)) p :=
    Finset.sum_nonneg fun p _ => hc₀ i p
  have dominate (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ E i (chosen i)) :
      Tendsto f l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost hf h
  have hb' := dominate (fun i => boundary i (chosen i) / μ i (chosen i)) hb₀ (by
    intro i
    unfold E fullBlockBudget
    linarith only [hl₀ i, hs₀ i, he i (chosen i)])
  have hl' := dominate (fun i => literalCornerBudget (tiles i) r hr (U i) (q i (chosen i))) hl₀ (by
    intro i
    unfold E fullBlockBudget
    linarith only [hb₀ i, hs₀ i, he i (chosen i)])
  have hc' (p : Chain r hr) :=
    dominate (fun i => chainCornerBudget (tiles i) r hr (U i) (q i (chosen i)) p) (fun i => hc₀ i p) (by
      intro i
      have hsingle := Finset.single_le_sum (fun t (_ : t ∈ Finset.univ) => hc₀ i t) (Finset.mem_univ p)
      unfold E fullBlockBudget
      linarith only [hb₀ i, hl₀ i, he i (chosen i), hsingle])
  have he' := dominate (fun i => extra i (chosen i)) (fun i => he i _) (by
    intro i
    unfold E fullBlockBudget
    linarith only [hb₀ i, hl₀ i, hs₀ i])
  exact ⟨hb',hl',hc',he'⟩

/-- Constant-input specialization of the varying theorem. -/
theorem choose_actual_stable_blocks (mark : Mark T)
    (U : ∀ i, Names T r hr → unitary (M i))
    (q : ∀ i, Y i → M i) (hq : ∀ i, Partition (q i)) (hn : ∀ i y, q i y ≠ 0)
    (exceptional : ∀ i, Finset (Y i))
    (boundary extra : ∀ i, Y i → ℝ)
    (hb : ∀ i y, 0 ≤ boundary i y) (he : ∀ i y, 0 ≤ extra i y)
    (hBoundary : Tendsto (fun i => ∑ y, boundary i y) l (𝓝 0))
    (hLiteral : Tendsto (fun i => literalGlobalBudget T r hr (U i)) l (𝓝 0))
    (hExtra : Tendsto (fun i => ∑ y, mass (q i y) * extra i y) l (𝓝 0))
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (q i y)) (exceptional i)) l (𝓝 0))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hW : ∀ᶠ i in l, 1 / 4 - ζ i ≤ markerGlobal (value (U i) (markerWord T r hr mark)))
    (stable : ∀ i, Y i → Prop) (hStable : ∀ᶠ i in l, ∀ y, y ∉ exceptional i → stable i y) :
    ∃ chosen : ∀ i, Y i,
      (∀ᶠ i in l, chosen i ∉ exceptional i ∧
        1 / 8 ≤ markerAt (q i (chosen i)) (value (U i) (markerWord T r hr mark)) ∧
        stable i (chosen i)) ∧
      Tendsto (fun i => fullBlockBudget T r hr (U i) (q i (chosen i))
        (boundary i (chosen i)) (extra i (chosen i))) l (𝓝 0) ∧
      Tendsto (fun i => boundary i (chosen i) / mass (q i (chosen i))) l (𝓝 0) ∧
      Tendsto (fun i => literalCornerBudget T r hr (U i) (q i (chosen i))) l (𝓝 0) ∧
      (∀ p : Chain r hr,
        Tendsto (fun i => chainCornerBudget T r hr (U i) (q i (chosen i)) p) l (𝓝 0)) ∧
      Tendsto (fun i => extra i (chosen i)) l (𝓝 0) :=
  choose_actual_stable_blocks_varying r hr l (fun _ => T) (fun _ => mark)
    U q hq hn exceptional boundary extra hb he hBoundary hLiteral hExtra hEx ζ hζ hW stable hStable


end
end HaltingLCS.QuadraticSelected
