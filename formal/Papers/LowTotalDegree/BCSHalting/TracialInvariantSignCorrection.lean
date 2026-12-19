module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterHammingMetric
public import Papers.LowTotalDegree.BCSHalting.SignCorrectionIteration
import Mathlib.Tactic

/-! The abstract geometric correction iteration on the genuine complete
Hamming space of invariant center signs. The pair defect is the concrete
multiplication defect for the three named transported columns. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialInvariantSignCorrection

open Filter CenterSignRounding TracialHilbertAction TracialCenterSignModule
open TracialCenterInvariantL2 TracialCenterCodeSeparation
open TracialCenterHamming TracialCenterHammingMetric SignCorrectionIteration
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

def conjugateSign (hPres : PreservesSigns dim Ω Z φ)
    (g : G) (a : Signs dim Ω Z) : Signs dim Ω Z :=
  ⟨φ g * a.val * (φ g)⁻¹, hPres g _ a.property⟩

theorem conjugate_hamming (hPres : PreservesSigns dim Ω Z φ)
    (g : G) (a b : Signs dim Ω Z) :
    hamming dim Ω Z (conjugateSign dim Ω Z φ hPres g a) (conjugateSign dim Ω Z φ hPres g b) =
      hamming dim Ω Z a b := by
  unfold hamming
  apply (negative_mass_eq_of_conj dim Ω Z φ hPres (a * b) _ g _).symm
  change φ g * (a.val * b.val) * (φ g)⁻¹ =
    (φ g * a.val * (φ g)⁻¹) * (φ g * b.val * (φ g)⁻¹)
  group

def invariantSigns (hPres : PreservesSigns dim Ω Z φ)
    (P : Subgroup G) : Set (Signs dim Ω Z) :=
  {a | ∀ g ∈ P, conjugateSign dim Ω Z φ hPres g a = a}

theorem invariant_closed (hPres : PreservesSigns dim Ω Z φ)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (P : Subgroup G) :
    @IsClosed (Signs dim Ω Z) (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace
      (invariantSigns dim Ω Z φ hPres P) := by
  let _ : MetricSpace (Signs dim Ω Z) := hammingMetric dim Ω Z hd
  let _ : TopologicalSpace (Signs dim Ω Z) :=
    (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace
  have hEq : invariantSigns dim Ω Z φ hPres P =
      ⋂ g : P, {a | conjugateSign dim Ω Z φ hPres g.val a = a} := by
    ext a
    rw [Set.mem_iInter]
    exact ⟨fun h g => h g.val g.property, fun h g hg => h ⟨g, hg⟩⟩
  rw [hEq]
  apply isClosed_iInter
  intro g
  have hIso : Isometry (conjugateSign dim Ω Z φ hPres g.val) :=
    Isometry.of_dist_eq (conjugate_hamming dim Ω Z φ hPres g.val)
  exact isClosed_eq hIso.continuous continuous_id

theorem hamming_mul_right (a b c : Signs dim Ω Z) :
    hamming dim Ω Z (a * c) (b * c) = hamming dim Ω Z a b := by
  have hc : c * c = 1 := Subtype.ext (sign_square dim (Ω : Filter ℕ) Z c.property)
  have h : (a * c) * (b * c) = a * b := by
    rw [mul_assoc a c (b * c), ← mul_assoc c b c, mul_comm c b, mul_assoc b c c, hc, mul_one]
  unfold hamming
  rw [h]

theorem hamming_mul_le (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (a b c d : Signs dim Ω Z) :
    hamming dim Ω Z (a * b) (c * d) ≤ hamming dim Ω Z a c + hamming dim Ω Z b d := by
  have h := hamming_triangle dim Ω Z hd (a * b) (c * b) (c * d)
  have h₂ : hamming dim Ω Z (c * b) (c * d) = hamming dim Ω Z b d := by
    rw [mul_comm c b, mul_comm c d, hamming_mul_right]
  rwa [h₂, hamming_mul_right] at h

def pairDefect (hPres : PreservesSigns dim Ω Z φ)
    (k₁ k₂ k₃ : G) (a : Signs dim Ω Z) : ℝ :=
  hamming dim Ω Z (conjugateSign dim Ω Z φ hPres k₁ a *
    conjugateSign dim Ω Z φ hPres k₂ a) (conjugateSign dim Ω Z φ hPres k₃ a)

theorem pairDefect_continuous (hPres : PreservesSigns dim Ω Z φ)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (k₁ k₂ k₃ : G) :
    @Continuous (Signs dim Ω Z) ℝ
      (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace inferInstance
      (pairDefect dim Ω Z φ hPres k₁ k₂ k₃) := by
  let _ : MetricSpace (Signs dim Ω Z) := hammingMetric dim Ω Z hd
  let _ : TopologicalSpace (Signs dim Ω Z) :=
    (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace
  have hC (g : G) : @Continuous (Signs dim Ω Z) (Signs dim Ω Z)
      (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace
      (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace
      (conjugateSign dim Ω Z φ hPres g) :=
    (Isometry.of_dist_eq (conjugate_hamming dim Ω Z φ hPres g)).continuous
  have hMul : LipschitzWith 2 (fun p : Signs dim Ω Z × Signs dim Ω Z => p.1 * p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change hamming dim Ω Z (p.1 * p.2) (q.1 * q.2) ≤ _
    refine (hamming_mul_le dim Ω Z hd p.1 p.2 q.1 q.2).trans ?_
    rw [Prod.dist_eq]
    change hamming dim Ω Z p.1 q.1 + hamming dim Ω Z p.2 q.2 ≤
      2 * max (hamming dim Ω Z p.1 q.1) (hamming dim Ω Z p.2 q.2)
    linarith only [le_max_left (hamming dim Ω Z p.1 q.1) (hamming dim Ω Z p.2 q.2),
      le_max_right (hamming dim Ω Z p.1 q.1) (hamming dim Ω Z p.2 q.2)]
  exact (hMul.continuous.comp ((hC k₁).prodMk (hC k₂))).dist (hC k₃)

theorem iterate_invariant_sign (hPres : PreservesSigns dim Ω Z φ)
    (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (P : Subgroup G) (k₁ k₂ k₃ : G)
    (hStep : ∀ a ∈ invariantSigns dim Ω Z φ hPres P,
      pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a ≤ 1 / 100 →
      ∃ b ∈ invariantSigns dim Ω Z φ hPres P,
        hamming dim Ω Z a b ≤ 2 * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a ∧
        pairDefect dim Ω Z φ hPres k₁ k₂ k₃ b ≤
          rate * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a)
    (a : Signs dim Ω Z) (ha : a ∈ invariantSigns dim Ω Z φ hPres P)
    (hSmall : pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a ≤ 1 / 100) :
    ∃ b ∈ invariantSigns dim Ω Z φ hPres P,
      pairDefect dim Ω Z φ hPres k₁ k₂ k₃ b = 0 ∧
        hamming dim Ω Z a b ≤ 3 * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a := by
  let _ : MetricSpace (Signs dim Ω Z) := hammingMetric dim Ω Z hd
  let _ : TopologicalSpace (Signs dim Ω Z) :=
    (hammingMetric dim Ω Z hd).toUniformSpace.toTopologicalSpace
  let _ : CompleteSpace (Signs dim Ω Z) := complete_hamming dim Ω Z hd hΩ
  let T := invariantSigns dim Ω Z φ hPres P
  let _ : CompleteSpace T := (invariant_closed dim Ω Z φ hPres hd P).completeSpace_coe
  let ρ := pairDefect dim Ω Z φ hPres k₁ k₂ k₃
  let ρ' (a : T) := ρ a.val
  have hContinuous : Continuous ρ' :=
    (pairDefect_continuous dim Ω Z φ hPres hd k₁ k₂ k₃).comp continuous_subtype_val
  have hPos (u : T) : 0 ≤ ρ' u := hamming_nonneg dim Ω Z _ _
  have hNext (u : T) (hu : ρ' u ≤ 1 / 100) :
      ∃ v : T, dist u v ≤ 2 * ρ' u ∧ ρ' v ≤ rate * ρ' u := by
    obtain ⟨b, hb, hDist, hρ⟩ := hStep u.val u.property hu
    exact ⟨⟨b, hb⟩, hDist, hρ⟩
  obtain ⟨b, h₀, hnear⟩ := exact_of_one_step ρ' hContinuous hPos hNext ⟨a, ha⟩ hSmall
  exact ⟨b.val, b.property, h₀, hnear⟩

end Papers.LowTotalDegree.BCSHalting.TracialInvariantSignCorrection
