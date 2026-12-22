module

public import Papers.LowTotalDegree.ProjectionPCPFieldSampler
import Mathlib.Tactic

/-! For the actual curve questions, the leading coefficient is exactly
the sampled noise. Keeping that coefficient instead of every coefficient
preserves the visible questions and avoids polynomial arithmetic in the
native sampler. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNoisePacking

open Polynomial Finset
open ProjectionPCPCurves ProjectionPCPFieldSampler
open scoped BigOperators

variable {F I : Type} [Field F] {p : ℕ}

theorem curve_coeff_noise (nodes : Fin p → F) (hNodes : Function.Injective nodes)
    (points : Fin p → I → F) (noise : I → F) (j : I) :
    (curve nodes points noise j).coeff p = noise j := by
  have hi :
      (Lagrange.interpolate Finset.univ nodes (fun i => points i j)).degree < (p : WithBot ℕ) := by
    simpa only [card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin p)))
        (fun i => points i j) hNodes.injOn
  have hm := Lagrange.nodal_monic (s := (univ : Finset (Fin p))) (v := nodes)
  have hn : (Lagrange.nodal univ nodes).coeff p = 1 := by
    simpa only [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin] using hm.coeff_natDegree
  rw [curve, coeff_add, coeff_eq_zero_of_degree_lt hi, coeff_C_mul, hn, mul_one, zero_add]

theorem point_scalar_recipe (nodes : Fin p → F) (points : Fin p → I → F)
    (noise : I → F) (u : F) (j : I) :
    point nodes points noise u j =
      (∑ a, points a j * ∏ b ∈ (univ : Finset (Fin p)).erase a,
        (nodes a - nodes b)⁻¹ * (u - nodes b)) +
      noise j * (∏ b, (u - nodes b)) := by
  unfold point curve
  rw [eval_add, eval_mul, eval_C, Lagrange.eval_nodal, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub, eval_X]

variable [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
  (C : Config F m ℓ q)

abbrev CurvePacket := Job F m ℓ × F × (Fin s → F[X])
abbrev NoisePacket := Job F m ℓ × F × (Fin s → F)

def noiseCode : CurvePacket (F := F) (m := m) (ℓ := ℓ) (s := s) →
    NoisePacket (F := F) (m := m) (ℓ := ℓ) (s := s)
  | (j, t, r) => (j, t, fun i => (r i).coeff (innerCount j))

def decodeNoise : NoisePacket (F := F) (m := m) (ℓ := ℓ) (s := s) →
    CurvePacket (F := F) (m := m) (ℓ := ℓ) (s := s)
  | (j, t, w) => (j, t, innerCurve C j t w)

theorem noiseCode_decodeNoise (j : Job F m ℓ) (t : F) (w : Fin s → F) :
    noiseCode (decodeNoise C (j, t, w)) = (j, t, w) := by
  change (j, t, fun i => (innerCurve C j t w i).coeff (innerCount j)) = (j, t, w)
  have he (i : Fin s) : (innerCurve C j t w i).coeff (innerCount j) = w i :=
    curve_coeff_noise _ (innerParameters_injective C j) _ _ _
  simp only [he]

def IsSampled (r : CurvePacket (F := F) (m := m) (ℓ := ℓ) (s := s)) : Prop :=
  ∃ w, innerCurve C r.1 r.2.1 w = r.2.2

theorem decodeNoise_noiseCode (r : CurvePacket (F := F) (m := m) (ℓ := ℓ) (s := s))
    (hr : IsSampled C r) : decodeNoise C (noiseCode r) = r := by
  obtain ⟨j, t, r⟩ := r
  obtain ⟨w, h⟩ := hr
  change innerCurve C j t w = r at h
  subst r
  change decodeNoise C (noiseCode (decodeNoise C (j, t, w))) = decodeNoise C (j, t, w)
  rw [noiseCode_decodeNoise]

theorem noiseCode_injective_on : Set.InjOn noiseCode
    {r : CurvePacket (F := F) (m := m) (ℓ := ℓ) (s := s) | IsSampled C r} := by
  intro r hr t ht hm
  exact (decodeNoise_noiseCode C r hr).symm.trans
    ((congrArg (decodeNoise C) hm).trans (decodeNoise_noiseCode C t ht))

end Papers.LowTotalDegree.ProjectionPCPFieldBitNoisePacking
