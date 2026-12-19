module
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Local two-sided gap estimates identify the exact relative
commutant of the selected corner in the tracial quotient. This does
not posit that a given approximate commutant is internal. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TracialLocalCommutant
open Filter TracialMatrixQuotient TracialActionGeometry
open scoped Topology BigOperators
variable {ι S : Type} [Fintype S] (dim : ι → ℕ) (ω : Filter ι)

noncomputable def localEnergy (U : S → BSeq dim) (X : BSeq dim) (i : ι) : ℝ :=
  ∑ s, (norm₂ dim i ((U s).val i * X.val i - X.val i * (U s).val i)) ^ 2

theorem energy_tendsto_of_commute (U : S → BSeq dim) (X : BSeq dim)
    (hX : ∀ s, Commute (q dim ω (U s)) (q dim ω X)) :
    Tendsto (localEnergy dim U X) ω (𝓝 0) := by
  have h (s : S) := (commute_iff_vanishing dim ω (U s) X).mp (hX s)
  have hsum := tendsto_finsetSum Finset.univ (fun s (_ : s ∈ Finset.univ) => (h s).pow 2)
  unfold localEnergy
  simpa only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using hsum

private theorem tendsto_zero_from_sq_le {f g : ι → ℝ} (hpos : ∀ i, 0 ≤ f i)
    (hg : Tendsto g ω (𝓝 0)) (hle : ∀ᶠ i in ω, f i ^ 2 ≤ g i) :
    Tendsto f ω (𝓝 0) := by
  have hgs : Tendsto (fun i => Real.sqrt (g i)) ω (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hg.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgs
    (Eventually.of_forall hpos) (hle.mono fun _ hi => Real.le_sqrt_of_sq_le hi)

theorem commute_of_energy_tendsto (U : S → BSeq dim) (X : BSeq dim)
    (hX : Tendsto (localEnergy dim U X) ω (𝓝 0)) (s : S) :
    Commute (q dim ω (U s)) (q dim ω X) := by
  apply (commute_iff_vanishing dim ω (U s) X).mpr
  apply tendsto_zero_from_sq_le ω (fun i => norm₂_nonneg dim i _) hX
  apply Eventually.of_forall
  intro i
  unfold localEnergy
  exact Finset.single_le_sum
    (f := fun s => (norm₂ dim i ((U s).val i * X.val i - X.val i * (U s).val i)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

theorem commutant_iff_local_image (U : S → BSeq dim) (E : BSeq dim → BSeq dim)
    (P : BSeq dim → Prop) (hEP : ∀ X, P (E X))
    (ρ : ι → ℝ) (hr : Tendsto ρ ω (𝓝 0)) (C : ℝ)
    (hnear : ∀ X, ∃ K : ℝ, ∀ᶠ i in ω,
      norm₂ dim i (X.val i - (E X).val i) ^ 2 ≤ C * localEnergy dim U X i + K * ρ i)
    (hrev : ∀ X, P X → ∃ K : ℝ, ∀ᶠ i in ω, localEnergy dim U X i ≤ K * ρ i)
    (x : RingQuotient dim ω) :
    (∀ s, Commute (q dim ω (U s)) x) ↔ ∃ X : BSeq dim, P X ∧ q dim ω X = x := by
  constructor
  · intro h
    obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hEn := energy_tendsto_of_commute dim ω U X h
    obtain ⟨K, hK⟩ := hnear X
    have h0 : Tendsto (fun i => C * localEnergy dim U X i + K * ρ i) ω (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hEn.const_mul C).add (hr.const_mul K)
    refine ⟨E X, hEP _, ?_⟩
    symm
    exact (q_eq_iff dim ω X (E X)).mpr
      (tendsto_zero_from_sq_le ω (fun i => norm₂_nonneg dim i _) h0 hK)
  · rintro ⟨X, hPX, rfl⟩ s
    apply commute_of_energy_tendsto dim ω U X _ s
    obtain ⟨K, hK⟩ := hrev X hPX
    have hd : Tendsto (fun i => K * ρ i) ω (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) hK

/-- The localized estimates for a changing conjugation preserve the
exact commutant, after identifying its fixed-generator energy. -/
theorem localized_commute (U : S → BSeq dim) (X A : BSeq dim) (ρ : ι → ℝ)
    (hX : ∀ s, Commute (q dim ω (U s)) (q dim ω X)) (hr : Tendsto ρ ω (𝓝 0))
    (C : ℝ) (hA : ∀ᶠ i in ω,
      norm₂ dim i (A.val i * X.val i - X.val i * A.val i) ^ 2 ≤
        C * localEnergy dim U X i + ρ i) :
    Commute (q dim ω A) (q dim ω X) := by
  have hen := energy_tendsto_of_commute dim ω U X hX
  have hh : Tendsto (fun i => C * localEnergy dim U X i + ρ i) ω (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hen.const_mul C).add hr
  exact (commute_iff_vanishing dim ω A X).mpr
    (tendsto_zero_from_sq_le ω (fun i => norm₂_nonneg dim i _) hh hA)

end Papers.LowTotalDegree.BCSHalting.TracialLocalCommutant
