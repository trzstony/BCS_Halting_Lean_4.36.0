import RelativeShearLaw
import Mathlib.Tactic

/-! The invisible tail of the finite character law is the zero
character of the preceding cutoff. It tends to zero on the
orthogonal complement of the entire translation-fixed subspace. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.ShearTailLimit

open WordCutoff RootShearCutoffs LinearShearDegrees FiniteColumnSpectrum
open FiniteShearModel RelativeShearLaw
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection Filter
open scoped HaltingLCS.SpectralRoots.FiniteColumnSpectrum Topology

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {I A G : Type} [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [Group G] [RootSystem I A G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)
variable (i k j : I) (hi : i ≠ j) (hk : k ≠ j)
variable (D : Submodule (ZMod 2) A) [Fintype D]

local instance cutoffFintype (n : ℕ) : Fintype (level D n) := Fintype.ofFinite _

def adjacent (n : ℕ) : Small D n × Small D n →ₗ[ZMod 2] Large D n × Large D n :=
  (inclusion D (Nat.le_succ n)).prodMap (inclusion D (Nat.le_succ n))

theorem fst_small (n : ℕ) (l : Dual (Large D n × Large D n)) (x : Small D n) :
    (fullPair D n l).1 x.val = (l.comp (adjacent D n)) (x,0) := by
  change (fullPair D n l).1 (inclusion D (Nat.le_succ n) x).val = _
  rw [fst_pairExtension]
  simp [adjacent]

theorem snd_small (n : ℕ) (l : Dual (Large D n × Large D n)) (x : Small D n) :
    (fullPair D n l).2 x.val = (l.comp (adjacent D n)) (0,x) := by
  change (fullPair D n l).2 (inclusion D (Nat.le_succ n) x).val = _
  rw [snd_pairExtension]
  simp [adjacent]

theorem vanishes_on_level (n : ℕ) (f : Character A)
    (hf : ∀ w : List D, w.length ≤ n → f (wordValue w) = 0) (x : Small D n) :
    f x.val = 0 := by
  have h : Small D n ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact hf w hw
  exact h x.property

theorem tail_eq_zero (n : ℕ) (l : Dual (Large D n × Large D n)) :
    pairLevel D n (fullPair D n l) = n+1 ↔ l.comp (adjacent D n) = 0 := by
  let p := fullPair D n l
  constructor
  · intro h
    have h₁ : n+1 ≤ cappedLevel D n p.1 := h ▸ min_le_left ..
    have h₂ : n+1 ≤ cappedLevel D n p.2 := h ▸ min_le_right ..
    apply LinearMap.ext
    rintro ⟨x,y⟩
    have f₁ := vanishes_on_level D n p.1 (fun w hw => zero_below D (n := n) w (by omega)) x
    have f₂ := vanishes_on_level D n p.2 (fun w hw => zero_below D (n := n) w (by omega)) y
    change (fullPair D n l).1 x.val = 0 at f₁
    change (fullPair D n l).2 y.val = 0 at f₂
    rw [fst_small] at f₁
    rw [snd_small] at f₂
    calc
      (l.comp (adjacent D n)) (x,y) =
          (l.comp (adjacent D n)) ((x,0)+(0,y)) := by simp
      _ = 0 := by rw [map_add, f₁, f₂, zero_add]
      _ = (0 : Dual (Small D n × Small D n)) (x,y) := rfl
  · intro h
    apply le_antisymm (pairLevel_le_cap D n p)
    have h₁ : n+1 ≤ cappedLevel D n p.1 := by
      apply le_cappedLevel_of_zero D le_rfl
      intro w hw
      let x : Small D n := ⟨wordValue w,word_mem_level D w (Nat.le_of_lt_succ hw)⟩
      exact (fst_small D n l x).trans (DFunLike.congr_fun h (x,0))
    have h₂ : n+1 ≤ cappedLevel D n p.2 := by
      apply le_cappedLevel_of_zero D le_rfl
      intro w hw
      let x : Small D n := ⟨wordValue w,word_mem_level D w (Nat.le_of_lt_succ hw)⟩
      exact (snd_small D n l x).trans (DFunLike.congr_fun h (0,x))
    exact le_min h₁ h₂

theorem restriction_adjacent (n : ℕ) :
    restrictAction (large U i k j hi hk D n) (adjacent D n) =
      restriction U i k j hi hk D n := by
  ext b x
  rfl

variable [CompleteSpace H]

theorem tail_as_projection (n : ℕ) (v : H) :
    mass (large U i k j hi hk D n) v {l | pairLevel D n (fullPair D n l) = n+1} =
      ‖(fixed U (translation D (column i k j hi hk) n)).starProjection v‖ ^ 2 := by
  have he : {l : Dual (Large D n × Large D n) | pairLevel D n (fullPair D n l) = n+1} =
      {l | l.comp (adjacent D n) ∈ ({0} : Set (Dual (Small D n × Small D n)))} := by
    ext l
    exact tail_eq_zero D n l
  rw [he, ← mass_preimage, restriction_adjacent, mass_zero_eq_projection]
  let f : Multiplicative (Small D n × Small D n) →* G :=
    (column i k j hi hk).comp
      (AddMonoidHom.toMultiplicative (pairIncl D n).toAddMonoidHom)
  have hf : fixed (restriction U i k j hi hk D n) ⊤ =
      fixed U (translation D (column i k j hi hk) n) :=
    fixed_comp_top U f
  congr 2
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hf.symm ▸ (fixed U (translation D (column i k j hi hk) n)).starProjection_apply_mem v
  · intro x hx
    exact (fixed U (translation D (column i k j hi hk) n)).starProjection_inner_eq_zero v x (hf ▸ hx)

theorem tail_to_zero (v : H)
    (hv : v ∈ (fixed U (translationRootGroup (G := G) i k j hi hk D))ᗮ) :
    Tendsto (fun n : ℕ =>
      mass (large U i k j hi hk D n) v {l | pairLevel D n (fullPair D n l) = n+1})
      atTop (𝓝 0) := by
  have he : (fun n : ℕ =>
      mass (large U i k j hi hk D n) v {l | pairLevel D n (fullPair D n l) = n+1}) =
      fun n : ℕ => ‖(fixed U (translation D (column i k j hi hk) n)).starProjection v‖ ^ 2 :=
    funext (fun n => tail_as_projection U i k j hi hk D n v)
  rw [he]
  have ht := fixed_tendsto (H := H) (G := G) D (column i k j hi hk) U v
  have h := ht.norm.pow 2
  have hz : (fixed U (translationRootGroup (G := G) i k j hi hk D)).starProjection v = 0 :=
    ((fixed U (translationRootGroup (G := G) i k j hi hk D)).starProjection_apply_eq_zero_iff).2 hv
  change Tendsto _ atTop (𝓝 (‖(fixed U (translationRootGroup (G := G) i k j hi hk D)).starProjection v‖ ^ 2)) at h
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact h

end HaltingLCS.SpectralRoots.ShearTailLimit
