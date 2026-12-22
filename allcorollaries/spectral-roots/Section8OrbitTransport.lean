import BinaryPointwiseStabilizer
import Mathlib.Tactic

/-! The canonical binary transports of Step 8 work unchanged in the
actual root group. These are only the orbit geometry lemmas: they
neither invoke the old three-generator algebra nor rebuild the BLR
analytic argument. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8OrbitTransport

open Papers.LowTotalDegree.BCSHalting
open AbstractBinarySpanAngle AbstractColumnStabilizer
open BinaryAdaptedCoordinates BinarySpanTransport

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))

abbrev Col (I : Type) := Columns (I := I)
abbrev BinGL (I : Type) [Fintype I] [DecidableEq I] := (Matrix I I (ZMod 2))ˣ

def line (a : Col I) : Submodule (ZMod 2) (Col I) := ZMod 2 ∙ a

/-- Exactly the rank-independent specifications of the prior
canonical Transports: reference at base is identity, and every
nonzero vector is reached. -/
structure Transports (base : Col I) where
  mat : Col I → BinGL I
  map_reference : ∀ a : Col I, a ≠ 0 → linearOfUnit (mat a) base = a
  at_reference : mat base = 1

private theorem map_conj_mul {X : Type*} [Group X] (P : Subgroup X) (g h : X) :
    P.map (MulAut.conj (g * h)).toMonoidHom =
      (P.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  change (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
  group

theorem line_stabilizer_covariance (N : BinGL I) (v : Col I) :
    spanStabilizer B (line (linearOfUnit N v)) =
      (spanStabilizer B (line v)).map (MulAut.conj (B.hom N)).toMonoidHom := by
  obtain ⟨D,M,hD⟩ := representable_span (line v)
  rw [spanStabilizer_eq_of_transport B (line v) D M hD]
  have he : (linearOfUnit (N*M)).toLinearMap =
      (linearOfUnit N).toLinearMap.comp (linearOfUnit M).toLinearMap :=
    LinearMap.ext fun w => linearOfUnit_mul N M w
  have hh : (coordinateSpan D).map (linearOfUnit (N*M)).toLinearMap =
      line (linearOfUnit N v) := by
    rw [he, Submodule.map_comp, hD]
    change (Submodule.span _ ({v} : Set (Col I))).map _ = Submodule.span _ {_}
    rw [Submodule.map_span,Set.image_singleton]
    rfl
  rw [spanStabilizer_eq_of_transport B _ D _ hh, map_mul, map_conj_mul]

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
variable (ρ : G →* Module.End (ZMod 2) M)

def FixedAt (a : Col I) (x : M) : Prop :=
  ∀ g ∈ spanStabilizer B (line a), ρ g x = x

open Classical in
def orbit {base : Col I} (T : Transports base) (x : M) (a : Col I) : M :=
  if a = 0 then 0 else ρ (B.hom (T.mat a)) x

theorem orbit_zero {base : Col I} (T : Transports base) (x : M) :
    orbit B ρ T x 0 = 0 := by simp [orbit]

theorem orbit_base {base : Col I} (T : Transports base) (hb : base ≠ 0) (x : M) :
    orbit B ρ T x base = x := by
  rw [orbit, ite_eq_right hb,T.at_reference,map_one,map_one]
  rfl

theorem orbit_of_transport {base : Col I} (T : Transports base) (hb : base ≠ 0)
    (x : M) (hx : FixedAt B ρ base x) (N : BinGL I) {a : Col I}
    (hN : linearOfUnit N base = a) :
    orbit B ρ T x a = ρ (B.hom N) x := by
  have ha : a ≠ 0 := by
    intro he
    apply hb
    apply (linearOfUnit N).injective
    rw [hN,he,map_zero]
  let R := N⁻¹ * T.mat a
  have hR : linearOfUnit R base = base := by
    dsimp only [R]
    rw [linearOfUnit_mul,T.map_reference a ha,← hN,linearOfUnit_inv_apply]
  have hMem : B.hom R ∈ spanStabilizer B (line base) := by
    apply BinaryPointwiseStabilizer.mem_spanStabilizer
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,hR]
  have hAct := hx _ hMem
  have hEq : T.mat a = N*R := by dsimp [R]; group
  unfold orbit
  rw [ite_eq_right ha,hEq,map_mul,map_mul,mul_apply_eq_comp,hAct]

theorem orbit_covariant {base : Col I} (T : Transports base) (hb : base ≠ 0)
    (x : M) (hx : FixedAt B ρ base x) (N : BinGL I) (a : Col I) :
    ρ (B.hom N) (orbit B ρ T x a) = orbit B ρ T x (linearOfUnit N a) := by
  by_cases ha : a = 0
  · simp only [ha,map_zero,orbit_zero]
  · have hh := T.map_reference a ha
    rw [orbit_of_transport B ρ T hb x hx (T.mat a) hh,
      orbit_of_transport B ρ T hb x hx (N*T.mat a) (by rw [linearOfUnit_mul,hh]),
      map_mul,map_mul,mul_apply_eq_comp]

theorem orbit_fixed {base : Col I} (T : Transports base) (hb : base ≠ 0)
    (x : M) (hx : FixedAt B ρ base x) (a : Col I) :
    FixedAt B ρ a (orbit B ρ T x a) := by
  intro g hg
  by_cases ha : a = 0
  · rw [ha,orbit_zero,map_zero]
  · let N := T.mat a
    have hN : linearOfUnit N base = a := T.map_reference a ha
    rw [orbit_of_transport B ρ T hb x hx N hN]
    rw [← hN,line_stabilizer_covariance B N base] at hg
    obtain ⟨t,ht,he⟩ := hg
    have hh : g * B.hom N = B.hom N * t := by
      rw [← he]
      change (B.hom N * t * (B.hom N)⁻¹) * B.hom N = B.hom N * t
      group
    rw [← mul_apply_eq_comp,← map_mul,hh,map_mul,mul_apply_eq_comp,hx _ ht]

theorem fixes_sum_of_orbits {base : Col I} (T : Transports base) (hb : base ≠ 0)
    (x : M) (hx : FixedAt B ρ base x) (a b : Col I)
    (W : Submodule (ZMod 2) (Col I)) (ha : a ∈ W) (hbW : b ∈ W)
    (g : G) (hg : g ∈ spanStabilizer B W) :
    ρ g (orbit B ρ T x a + orbit B ρ T x b) =
      orbit B ρ T x a + orbit B ρ T x b := by
  have hA : line a ≤ W := (Submodule.span_singleton_le_iff_mem a W).mpr ha
  have hB : line b ≤ W := (Submodule.span_singleton_le_iff_mem b W).mpr hbW
  rw [map_add,orbit_fixed B ρ T hb x hx a g (spanStabilizer_anti B hA hg),
    orbit_fixed B ρ T hb x hx b g (spanStabilizer_anti B hB hg)]

end HaltingLCS.SpectralRoots.Section8OrbitTransport
