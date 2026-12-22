module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! Scalarity of bounded real center fixed points implies full complex
L² ergodicity on the closed span of signs. Projecting a sign belongs
to the same coordinate real box by convex averaging. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialErgodicFromCenterBox
open Filter TracialHilbertAction TracialCenterInvariantL2 TracialCenterMeanCoefficients
open CenterSignRounding TracialUnitaryQuotient HilbertSubgroupProjection
open scoped Topology

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable {G : Type} [Group G] (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)

theorem ergodic_of_box (hΩ : (Ω : Filter ℕ) ≤ atTop) (hPres : PreservesSigns dim Ω Z φ)
    (hscalar : ∀ x ∈ box dim Ω Z, x ∈ fixed (tracialIso dim Ω φ) ⊤ →
      x ∈ ℂ ∙ coeL2 dim Ω 1) :
    centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1 := by
  let M := ℂ ∙ coeL2 dim Ω (1 : E dim Ω)
  let D := fixed (tracialIso dim Ω φ) (⊤ : Subgroup G)
  let L := expectation (tracialIso dim Ω φ) (⊤ : Subgroup G)
  have hpre : IsClosed ((M.comap L.toLinearMap : Submodule ℂ (L2 dim Ω)) : Set (L2 dim Ω)) :=
    M.isClosed_of_finiteDimensional.preimage L.continuous
  have hsp : Submodule.span ℂ (Set.range (signVector dim Ω Z)) ≤ M.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply hscalar
    · exact projected_sign_in_box dim Ω Z φ hΩ hPres ⊤ a
    · exact (D.orthogonalProjectionOnto (signVector dim Ω Z a)).property
  have hsub : centerSpace dim Ω Z ≤ M.comap L.toLinearMap :=
    Submodule.topologicalClosure_minimal _ hsp hpre
  intro x hx
  have hc : x ∈ centerSpace dim Ω Z := hx.1
  have hd : x ∈ D := hx.2
  have hL : L x = x := D.starProjection_eq_self_iff.mpr hd
  have hs : L x ∈ M := hsub hc
  exact hL ▸ hs

end Papers.LowTotalDegree.BCSHalting.TracialErgodicFromCenterBox
