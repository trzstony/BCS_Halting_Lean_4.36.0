module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Finite quadrature for compact features

A Bochner integral of a finite-dimensional feature on a compact range has an exact finite
positive quadrature. A finite family of features can be combined in a product, so a single
quadrature preserves all of them at once.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

universe u

open Set Finset MeasureTheory Function
open scoped Topology

private theorem sum_ofSupportedEmbedding {ι κ G : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid G] (e : ι ↪ κ) (f : κ → G)
    (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.map e, f j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ h => hf j ?_
      rintro ⟨i, rfl⟩
      exact h (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    _ = _ := Finset.sum_map _ e _

/-- The convex hull of a nonempty compact set in a finite-dimensional real normed space
is compact. The finite continuous parameterization uses Carathéodory's theorem. -/
theorem isCompact_convexHull_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) :
    IsCompact (convexHull ℝ s) := by
  classical
  let k := Fin (Module.finrank ℝ E + 1)
  let p (a : (k → ℝ) × (k → E)) : E := ∑ i, a.1 i • a.2 i
  let weights : Set (k → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hWeights : IsCompact weights := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · change IsClosed ({w : k → ℝ | ∀ i, 0 ≤ w i} ∩ {w : k → ℝ | ∑ i, w i = 1})
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const
        (continuous_apply i)).inter (isClosed_eq (by fun_prop) continuous_const)
    · have hb : Bornology.IsBounded (Metric.closedBall (0 : k → ℝ) 1) :=
        Metric.isBounded_closedBall
      refine hb.subset ?_
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
      exact (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
  let K : Set ((k → ℝ) × (k → E)) := weights ×ˢ Set.pi Set.univ (fun _ => s)
  have hK : IsCompact K := hWeights.prod (isCompact_univ_pi fun _ => hs)
  have hp : Continuous p := by
    unfold p
    fun_prop
  suffices hh : p '' K = convexHull ℝ s by rw [← hh]; exact hK.image hp
  ext x
  constructor
  · rintro ⟨⟨w, z⟩, hz, rfl⟩
    have hw : w ∈ weights := hz.1
    have hz' : ∀ i, z i ∈ s := fun i => hz.2 i (Set.mem_univ i)
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ s (hz' i))
  · intro hx
    obtain ⟨ι, _, z, w, hzs, ha, hw, hw1, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hk : Fintype.card ι ≤ Fintype.card k := by
      simpa only [k, Fintype.card_fin] using ha.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le (vectorSpan ℝ (Set.range z))))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
    obtain ⟨z₀, hz₀⟩ := hne
    let w' : k → ℝ := Function.extend e w (fun _ => 0)
    let z' : k → E := Function.extend e z (fun _ => z₀)
    have hw' (i : ι) : w' (e i) = w i := e.injective.extend_apply _ _ _
    have hz' (i : ι) : z' (e i) = z i := e.injective.extend_apply _ _ _
    have hw'₀ (j : k) (hj : j ∉ Set.range e) : w' j = 0 :=
      Function.extend_apply' _ _ _ hj
    have hz'₀ (j : k) (hj : j ∉ Set.range e) : z' j = z₀ :=
      Function.extend_apply' _ _ _ hj
    refine ⟨(w', z'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro j
      change 0 ≤ w' j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hw']
        exact (hw i).le
      · rw [hw'₀ j hj]
    · rw [sum_ofSupportedEmbedding e w' hw'₀]
      simpa only [hw'] using hw1
    · intro j _
      change z' j ∈ s
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hz']
        exact hzs (Set.mem_range_self i)
      · rw [hz'₀ j hj]
        exact hz₀
    · change ∑ j, w' j • z' j = x
      rw [sum_ofSupportedEmbedding e (fun j => w' j • z' j)
        (fun j hj => by rw [hw'₀ j hj, zero_smul])]
      simpa only [hw', hz'] using hcomb

/-- A finite-dimensional Bochner integral of a continuous feature with compact input
range is an exact positive convex combination of feature evaluations. -/
theorem exists_compact_quadrature {α T : Type*} {E : Type u}
    [MeasurableSpace α] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set T} (hs : IsCompact s)
    (f : T → E) (hf : Continuous f) (B : α → T)
    (hB : ∀ᵐ i ∂μ, B i ∈ s) (hF : AEStronglyMeasurable (fun i => f (B i)) μ) :
    ∃ (J : Type u) (_ : Fintype J) (v : J → T) (w : J → ℝ),
      (∀ j, v j ∈ s) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∫ i, f (B i) ∂μ = ∑ j, w j • f (v j) := by
  let t : Set E := f '' s
  have ht : IsCompact t := hs.image hf
  obtain ⟨i, hi⟩ := hB.exists
  have htne : t.Nonempty := ⟨f (B i), B i, hi, rfl⟩
  have hFt : ∀ᵐ i ∂μ, f (B i) ∈ t := hB.mono fun i hi => ⟨B i, hi, rfl⟩
  obtain ⟨K, hK⟩ := ht.isBounded.exists_norm_le
  have hi : Integrable (fun i => f (B i)) μ :=
    Integrable.of_bound hF K (hFt.mono fun i hi => hK _ hi)
  have hI := (convex_convexHull ℝ t).integral_mem
    (isCompact_convexHull_of_compact ht htne).isClosed
    (hFt.mono fun _ h => subset_convexHull ℝ t h) hi
  obtain ⟨J, _, z, w, hzt, _, hw, hmass, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hI
  choose v hv hz using fun j => hzt (Set.mem_range_self j)
  exact ⟨J, ‹Fintype J›, v, w, hv, fun j => (hw j).le, hmass,
    hsum.symm.trans (Finset.sum_congr rfl fun j _ => congrArg (fun x => w j • x) (hz j).symm)⟩

end Papers.LowTotalDegree.Joint
