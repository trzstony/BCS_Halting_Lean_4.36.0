module

public import Papers.LowTotalDegree.BCSHalting.TracialSignSeparation
public import Papers.LowTotalDegree.BCSHalting.TracialCenterInvariantL2
import Mathlib.Tactic

/-! Separation directly for the actual binary sign group. Conjugate signs
have equal mass; the two scalar means are obtained by projecting the
invariant closed center and using its ergodicity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterCodeSeparation

open Filter UniformSpace CenterSignRounding TracialHilbertAction TracialQuotientAction
open TracialActionGeometry TracialCenterSignModule TracialSignIndicators TracialLimitFunctional
open TracialCenterInvariantL2 TracialSignSeparation
open TracialUnitaryQuotient (GroupQuotient)
open HilbertSubgroupProjection
open CorrectedCodeMatrixAction ElementaryBlockColumns BinarySpanAngle ElementaryCoordinateAngle

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)
variable {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "el" => signElement dim Ω Z
local notation "sv" => signVector dim Ω Z

theorem signElement_injective : Function.Injective el := by
  intro a b h
  apply Subtype.ext
  apply embedUnits_injective dim (Ω : Filter ι)
  exact Units.ext h

theorem signElement_one : el 1 = 1 := by
  simp only [signElement, Subgroup.coe_one, map_one, Units.val_one]

theorem signElement_mul (a b : Signs dim Ω Z) : el (a * b) = el a * el b := by
  simp only [signElement, Subgroup.coe_mul, map_mul, Units.val_mul]

theorem signElement_self (a : Signs dim Ω Z) : el a * el a = 1 := by
  unfold signElement
  rw [← Units.val_mul, ← map_mul, sign_square dim (Ω : Filter ι) Z a.property,
    map_one, Units.val_one]

theorem signElement_star (a : Signs dim Ω Z) : star (el a) = el a := by
  unfold signElement
  rw [embedUnits_star]
  have h := inv_eq_of_mul_eq_one_left (sign_square dim (Ω : Filter ι) Z a.property)
  change ((embedUnits dim (Ω : Filter ι) a.val)⁻¹).val =
    (embedUnits dim (Ω : Filter ι) a.val).val
  rw [← map_inv, h]

theorem negative_sign_event (a : Signs dim Ω Z) : IsEvent dim Ω (negative dim Ω (el a)) :=
  negative_isEvent dim Ω _ (signElement_star dim Ω Z a) (signElement_self dim Ω Z a)

variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

theorem negative_fixed (h : PreservesSigns dim Ω Z φ) (P : Subgroup G)
    (a : Signs dim Ω Z)
    (ha : ∀ g ∈ P, φ g * a.val * (φ g)⁻¹ = a.val) :
    coeL2 dim Ω (negative dim Ω (el a)) ∈ fixed (tracialIso dim Ω φ) P := by
  intro g hg
  have ha' : (⟨φ g * a.val * (φ g)⁻¹, h g _ a.property⟩ : Signs dim Ω Z) = a :=
    Subtype.ext (ha g hg)
  have hs := signVector_conj dim Ω Z φ g a h
  rw [ha'] at hs
  have hOne : tracialIso dim Ω φ g (coeL2 dim Ω 1) = coeL2 dim Ω 1 :=
    traceVector_fixed dim Ω φ g
  have hNeg : coeL2 dim Ω (negative dim Ω (el a)) =
      (1 / 2 : ℂ) • (coeL2 dim Ω 1 - sv a) := by
    unfold negative coeL2
    rw [Completion.coe_smul, Completion.coe_sub]
    rfl
  rw [hNeg, (tracialIso dim Ω φ g).map_smul, map_sub, hOne, hs]

theorem negative_mass_eq_of_conj (h : PreservesSigns dim Ω Z φ)
    (a b : Signs dim Ω Z) (g : G) (hg : φ g * a.val * (φ g)⁻¹ = b.val) :
    mass dim Ω (negative dim Ω (el a)) = mass dim Ω (negative dim Ω (el b)) := by
  have hb : (⟨φ g * a.val * (φ g)⁻¹, h g _ a.property⟩ : Signs dim Ω Z) = b := Subtype.ext hg
  have hConj := signElement_conj dim Ω Z φ g a h
  rw [hb] at hConj
  have ht : traceFun dim Ω (exactAction dim (Ω : Filter ι) φ g (el a)) =
      traceFun dim Ω (el a) := trace_unit_conjugation dim Ω
        (embedUnits dim (Ω : Filter ι) (φ g)) (el a)
  rw [hConj] at ht
  unfold mass negative
  rw [TracialHilbertCore.trace_smul, TracialHilbertCore.trace_smul]
  have hSub (x y : E dim Ω) :
      traceFun dim Ω (x - y) = traceFun dim Ω x - traceFun dim Ω y :=
    (TracialHilbertCore.traceLinear dim Ω).map_sub x y
  rw [hSub, hSub, ht]

section Elementary

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (ψ : elementary I A →* GroupQuotient Ω dim)

local notation "U" => tracialIso dim Ω ψ
local notation "p" => fun a : Signs dim Ω Z => mass dim Ω (negative dim Ω (el a))

/-- Separation of a nonidentity corrected sign from the constant sign,
for the two independent column spans and the sum-column orbit. -/
theorem sign_group_separation
    (V W : Submodule (ZMod 2) (BinaryAdaptedCoordinates.Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2) (hDisj : V ⊓ W = ⊥)
    (hKaz : ∀ (L : Set I) [Fintype (ElementaryTupleFixedGeometry.Complement L)],
      ∀ x ∈ (fixed U (diagonal L))ᗮ, ∃ g : DiagRoot (A := A) L,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (ElementaryTupleFixedGeometry.Complement L)) *
          ‖x‖ ≤ ‖TracialCompletionAction.action dim Ω ψ (g.operator L) x - x‖)
    (hPres : PreservesSigns dim Ω Z ψ)
    (hErgodic : centerSpace dim Ω Z ⊓ fixed U ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i)
    (a b : Signs dim Ω Z) (hne : a ≠ 1)
    (ha : ∀ g ∈ spanStabilizer V, ψ g * a.val * (ψ g)⁻¹ = a.val)
    (hb : ∀ g ∈ spanStabilizer W, ψ g * b.val * (ψ g)⁻¹ = b.val)
    (g₁ g₂ : elementary I A)
    (h₁ : ψ g₁ * a.val * (ψ g₁)⁻¹ = b.val)
    (h₂ : ψ g₂ * a.val * (ψ g₂)⁻¹ = (a * b).val) :
    |p a - 1 / 2| ≤ 1 / 10000 := by
  have hNontrivial : el a ≠ 1 := by
    intro hc
    apply hne (signElement_injective dim Ω Z _)
    rw [signElement_one, hc]
  have hMean (x : Signs dim Ω Z) := center_project_eq_mean dim Ω Z ψ hPres hErgodic
    hd (negative_sign_event dim Ω Z x) (negative_mem_center dim Ω Z x)
  have hSame := (negative_mass_eq_of_conj dim Ω Z ψ hPres a b g₁ h₁).symm
  have hProd := (negative_mass_eq_of_conj dim Ω Z ψ hPres a (a * b) g₂ h₂).symm
  rw [signElement_mul] at hProd
  exact tracial_codeword_separation dim Ω ψ V W hr hV hW hDisj hKaz hd
    (signElement_star dim Ω Z a) (signElement_self dim Ω Z a)
    (signElement_star dim Ω Z b) (signElement_self dim Ω Z b) hNontrivial
    (hMean a) (hMean b) (negative_fixed dim Ω Z ψ hPres _ a ha)
    (negative_fixed dim Ω Z ψ hPres _ b hb) hSame hProd

end Elementary
end Papers.LowTotalDegree.BCSHalting.TracialCenterCodeSeparation
