import Section8OrbitTransport
import Section8RootModuleReuse
import Papers.LowTotalDegree.BCSHalting.TracialBinaryOrbit

/-! The tracial center signs with the actual abstract-root orbit. This
adapter identifies the multiplicative sign presentation with the
already checked binary-linear orbit, without a matrix factorization. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8TracialOrbit

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix CenterSignRounding TracialUnitaryQuotient RootSystem
open BinaryAdaptedCoordinates BinarySpanTransport BinaryFrameTransitivity BinaryBLRRows
open TracialCenterSignModule TracialCenterInvariantL2 TracialCenterHamming
open TracialInvariantSignCorrection AbstractBinarySpanAngle

variable {I A G : Type} [Fintype I] [DecidableEq I] [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "V" => Columns (I := I)
local notation "M₂" => (Matrix I I (ZMod 2))ˣ
local notation "S" => Signs dim Ω Z
local notation "P" => spanStabilizer B

open Classical in
def transports {base : V} (hb : base ≠ 0) : Section8OrbitTransport.Transports base where
  mat a := if a = base then 1 else if h : a = 0 then 1 else
    TracialBinaryOrbit.columnMatrix hb a h
  map_reference a ha := by
    by_cases he : a = base
    · subst a
      simpa only [ite_true] using linearOfUnit_one base
    · simpa only [ite_eq_right he,dite_eq_right ha] using
        TracialBinaryOrbit.columnMatrix_spec hb a ha
  at_reference := by simp

theorem spanStabilizer_bot : P ⊥ = ⊤ := by
  have hD : coordinateSpan (∅ : Set I) = ⊥ := by
    rw [coordinateSpan_basis]
    have he : (Set.range (fun j : (∅ : Set I) => (Pi.single j.val 1 : V))) = ∅ := by
      ext x
      simp
    rw [he, Submodule.span_empty]
  have hMap : (coordinateSpan (∅ : Set I)).map (linearOfUnit (1 : M₂)).toLinearMap = ⊥ := by
    rw [hD, Submodule.map_bot]
  rw [spanStabilizer_eq_of_transport B _ _ 1 hMap, map_one]
  have hm : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id _ := by ext g; simp
  rw [hm,Subgroup.map_id]
  have he : AbstractColumnStabilizer.outside (A := A) (∅ : Set I) =
      Subgroup.closure {g : G | ∃ (i j : I) (hij : i ≠ j) (a : A),
        g = root i j hij a} := by
    unfold AbstractColumnStabilizer.outside
    congr 1
    ext x
    constructor
    · rintro ⟨i,j,hij,_,a,h⟩
      exact ⟨i,j,hij,a,h⟩
    · rintro ⟨i,j,hij,a,h⟩
      exact ⟨i,j,hij,by simp,a,h⟩
  rw [he,RootSystem.generates (I := I) (A := A)]

variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "C" => conjugateSign dim Ω Z φ hPres
local notation "ρ" => signAction dim (Ω : Filter ℕ) Z φ hPres
local notation "hdist" => hamming dim Ω Z

def Fixed (a : V) (h : S) : Prop :=
  ∀ g ∈ P (line a), φ g * h.val * (φ g)⁻¹ = h.val

theorem fixedAt_iff (a : V) (h : S) :
    Section8OrbitTransport.FixedAt B ρ a (Additive.ofMul h) ↔ Fixed B dim Ω Z φ a h := by
  constructor
  · intro hh g hg
    exact congrArg (fun s : SignModule dim (Ω : Filter ℕ) Z => s.toMul.val) (hh g hg)
  · intro hh g hg
    exact Subtype.ext (hh g hg)

def orbit {base : V} (hb : base ≠ 0) (x : S) (a : V) : S :=
  (Section8OrbitTransport.orbit B ρ (transports hb) (Additive.ofMul x) a).toMul

theorem orbit_eq_of_nonzero {base : V} (hb : base ≠ 0) (x : S) {a : V} (ha : a ≠ 0) :
    orbit B dim Ω Z φ hPres hb x a = C (B.hom ((transports hb).mat a)) x := by
  unfold orbit Section8OrbitTransport.orbit
  rw [ite_eq_right ha]
  rfl

theorem orbit_of_transport {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed B dim Ω Z φ base h)
    (M : M₂) {a : V} (hM : linearOfUnit M base = a) :
    orbit B dim Ω Z φ hPres hb h a = C (B.hom M) h :=
  congrArg Additive.toMul (Section8OrbitTransport.orbit_of_transport B ρ (transports hb) hb _
    ((fixedAt_iff B dim Ω Z φ hPres _ _).2 hh) M hM)

theorem orbit_zero {base : V} (hb : base ≠ 0) (h : S) :
    orbit B dim Ω Z φ hPres hb h 0 = 1 :=
  congrArg Additive.toMul (Section8OrbitTransport.orbit_zero B ρ (transports hb) (Additive.ofMul h))

theorem orbit_base {base : V} (hb : base ≠ 0) (h : S) :
    orbit B dim Ω Z φ hPres hb h base = h :=
  congrArg Additive.toMul (Section8OrbitTransport.orbit_base B ρ (transports hb) hb (Additive.ofMul h))

theorem orbit_covariant {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed B dim Ω Z φ base h)
    (M : M₂) (a : V) :
    C (B.hom M) (orbit B dim Ω Z φ hPres hb h a) =
      orbit B dim Ω Z φ hPres hb h (linearOfUnit M a) :=
  congrArg Additive.toMul (Section8OrbitTransport.orbit_covariant B ρ (transports hb) hb _
    ((fixedAt_iff B dim Ω Z φ hPres _ _).2 hh) M a)

theorem orbit_fixed {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed B dim Ω Z φ base h) (a : V) :
    Fixed B dim Ω Z φ a (orbit B dim Ω Z φ hPres hb h a) :=
  (fixedAt_iff B dim Ω Z φ hPres _ _).1 (Section8OrbitTransport.orbit_fixed B ρ (transports hb) hb _
    ((fixedAt_iff B dim Ω Z φ hPres _ _).2 hh) a)

def pred {base : V} (hb : base ≠ 0) (x : S) (a v : V) : S :=
  orbit B dim Ω Z φ hPres hb x v * orbit B dim Ω Z φ hPres hb x (v + a)

def defect {base : V} (hb : base ≠ 0) (x : S) (a b : V) : ℝ :=
  hdist (orbit B dim Ω Z φ hPres hb x a * orbit B dim Ω Z φ hPres hb x b)
    (orbit B dim Ω Z φ hPres hb x (a + b))

set_option maxHeartbeats 1000000 in
theorem defect_uniform {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed B dim Ω Z φ base h)
    {a b v w : V} (h₁ : LinearIndependent (ZMod 2) ![a, b])
    (h₂ : LinearIndependent (ZMod 2) ![v, w]) :
    defect B dim Ω Z φ hPres hb h v w = defect B dim Ω Z φ hPres hb h a b := by
  obtain ⟨M, hM⟩ := frame_transitive ![a, b] ![v, w] h₁ h₂
  have hMa : linearOfUnit M a = v := hM 0
  have hMb : linearOfUnit M b = w := hM 1
  have hMs : linearOfUnit M (a + b) = v + w := by rw [map_add, hMa, hMb]
  unfold defect
  let f := orbit B dim Ω Z φ hPres hb h
  change hdist (f v * f w) (f (v + w)) = hdist (f a * f b) (f (a + b))
  calc
    _ = hdist (C (B.hom M) (f a * f b)) (C (B.hom M) (f (a + b))) := by
      rw [TracialBinaryOrbit.conj_mul_sign, orbit_covariant B dim Ω Z φ hPres hb h hh M a,
        orbit_covariant B dim Ω Z φ hPres hb h hh M b,
        orbit_covariant B dim Ω Z φ hPres hb h hh M (a + b), hMa, hMb, hMs]
    _ = _ := conjugate_hamming dim Ω Z φ hPres _ _ _

end HaltingLCS.SpectralRoots.Section8TracialOrbit
