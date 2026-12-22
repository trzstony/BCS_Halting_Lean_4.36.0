module
public import Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic

/-! An actual partial multiplication family on the growing finite
word lists yields an exact action of a group represented by germs. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GrowingLocalAction
open Filter TracialUnitaryQuotient SlofstraSixRows TracialQuotientAction
open BaseRestrictionGap (U)
open scoped Topology

variable {ι G K : Type} [Group G] [Group K] (ω : Filter ι) (dim : ι → ℕ)

structure Tests where
  available : ι → Set G
  value : (i : ι) → G → U (Fin (dim i))
  err : ι → ℝ
  tends : Tendsto err ω (𝓝 0)
  one : ∀ i, 1 ∈ available i → hsDistance (value i 1) 1 ≤ err i
  mul : ∀ i a b, a ∈ available i → b ∈ available i → a * b ∈ available i →
    hsDistance (value i (a * b)) (value i a * value i b) ≤ err i

variable (T : Tests (G := G) ω dim) (φ : K →* Germ ω G)

theorem representatives_exists :
    ∃ f : K → ι → G, ∀ a, (f a : Germ ω G) = φ a := by
  classical
  have h (a : K) : ∃ f : ι → G, (f : Germ ω G) = φ a := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep (φ a)
    exact ⟨g, hg⟩
  choose f hf using h
  exact ⟨f, hf⟩

theorem tendsto_one (f : K → ι → G) (hf : ∀ a, (f a : Germ ω G) = φ a)
    (hc : ∀ a, ∀ᶠ i in ω, f a i ∈ T.available i) :
    Tendsto (fun i => hsDistance (T.value i (f 1 i)) 1) ω (𝓝 0) := by
  have he : f 1 =ᶠ[ω] (fun _ => (1 : G)) := Germ.coe_eq.mp
    (show (f 1 : Germ ω G) = 1 by rw [hf, map_one])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T.tends
    (Eventually.of_forall fun i => distance_nonneg _ _)
  filter_upwards [he, hc 1] with i h₁ h₂
  have h₁' : f 1 i = 1 := h₁
  rw [h₁'] at h₂ ⊢
  exact T.one i h₂

theorem tendsto_mul (f : K → ι → G) (hf : ∀ a, (f a : Germ ω G) = φ a)
    (hc : ∀ a, ∀ᶠ i in ω, f a i ∈ T.available i) (a b : K) :
    Tendsto (fun i => hsDistance (T.value i (f (a * b) i))
      (T.value i (f a i) * T.value i (f b i))) ω (𝓝 0) := by
  have he : f (a * b) =ᶠ[ω] fun i => f a i * f b i := Germ.coe_eq.mp
    (show (f (a * b) : Germ ω G) = (f a : Germ ω G) * (f b : Germ ω G) by rw [hf, hf, hf, map_mul])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T.tends
    (Eventually.of_forall fun i => distance_nonneg _ _)
  filter_upwards [he, hc a, hc b, hc (a * b)] with i h₁ ha hb hab
  have h₁' : f (a * b) i = f a i * f b i := h₁
  rw [h₁'] at hab ⊢
  exact T.mul i _ _ ha hb hab

def representation (f : K → ι → G) (hf : ∀ a, (f a : Germ ω G) = φ a)
    (hc : ∀ a, ∀ᶠ i in ω, f a i ∈ T.available i) :
    K →* GroupQuotient ω dim :=
  ofAsymptoticMul ω dim (fun a i => T.value i (f a i))
    (tendsto_one ω dim T φ f hf hc) (tendsto_mul ω dim T φ f hf hc)

theorem representation_independent (f g : K → ι → G)
    (hf : ∀ a, (f a : Germ ω G) = φ a) (hg : ∀ a, (g a : Germ ω G) = φ a)
    (hF : ∀ a, ∀ᶠ i in ω, f a i ∈ T.available i)
    (hG : ∀ a, ∀ᶠ i in ω, g a i ∈ T.available i) :
    representation ω dim T φ f hf hF = representation ω dim T φ g hg hG := by
  ext a
  change q ω dim (fun i => T.value i (f a i)) = q ω dim (fun i => T.value i (g a i))
  apply (q_eq_iff ω dim _ _).mpr
  have he : f a =ᶠ[ω] g a := Germ.coe_eq.mp ((hf a).trans (hg a).symm)
  have hz : Tendsto (fun _ : ι => (0 : ℝ)) ω (𝓝 0) := tendsto_const_nhds
  apply hz.congr'
  filter_upwards [he] with i hi
  rw [hi]
  exact (distance_self (T.value i (g a i))).symm

end Papers.LowTotalDegree.BCSHalting.GrowingLocalAction
