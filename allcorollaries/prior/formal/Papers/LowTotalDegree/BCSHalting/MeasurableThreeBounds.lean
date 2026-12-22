module

public import Papers.LowTotalDegree.BCSHalting.CompactArgminSelection
import Mathlib.Tactic

/-! Select all three decoder bounds simultaneously for an arbitrary measurable seed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Set

theorem measurable_three_bounds
    {S Y : Type*} [MeasurableSpace S] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : Set Y) (hK : IsCompact K) (hne : K.Nonempty)
    (b₁ b₂ b₃ : S × Y → ℝ)
    (hm₁ : Measurable b₁) (hm₂ : Measurable b₂) (hm₃ : Measurable b₃)
    (hc₁ : ∀ s, ContinuousOn (fun a => b₁ (s, a)) K)
    (hc₂ : ∀ s, ContinuousOn (fun a => b₂ (s, a)) K)
    (hc₃ : ∀ s, ContinuousOn (fun a => b₃ (s, a)) K)
    (hpoint : ∀ s, ∃ a ∈ K, b₁ (s, a) ≤ 0 ∧ b₂ (s, a) ≤ 0 ∧ b₃ (s, a) ≤ 0) :
    ∃ π : S → Y, Measurable π ∧ ∀ s,
      π s ∈ K ∧ b₁ (s, π s) ≤ 0 ∧ b₂ (s, π s) ≤ 0 ∧ b₃ (s, π s) ≤ 0 := by
  let f (v : S × Y) := max 0 (max (b₁ v) (max (b₂ v) (b₃ v)))
  have hf : Measurable f := measurable_const.max (hm₁.max (hm₂.max hm₃))
  have hc s : ContinuousOn (fun a => f (s, a)) K :=
    (continuousOn_const : ContinuousOn (fun _ : Y => (0 : ℝ)) K).sup
      ((hc₁ s).sup ((hc₂ s).sup (hc₃ s)))
  obtain ⟨π, hπ, hmin⟩ := Selection.borelMeasurable_compact_argmin_selector K hK hne f hf hc
  refine ⟨π, hπ, fun s => ⟨(hmin s).1, ?_⟩⟩
  obtain ⟨a, ha, h₁, h₂, h₃⟩ := hpoint s
  have hf₀ : f (s, a) ≤ 0 := max_le le_rfl (max_le h₁ (max_le h₂ h₃))
  have h := ((hmin s).2 a ha).trans hf₀
  change max 0 (max (b₁ (s, π s)) (max (b₂ (s, π s)) (b₃ (s, π s)))) ≤ 0 at h
  simpa only [max_le_iff, le_refl, true_and] using h

end Papers.LowTotalDegree.BCSHalting
