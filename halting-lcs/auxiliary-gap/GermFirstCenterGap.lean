import GermFirstBlock
import RootWalkLimit
import CenterPartition
import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingRealization

/-! The inherited P projection bound for the actual lazy walk on
finite center atoms. Only the bounded-class projection representative
remains to bridge this to the weighted expanding partition. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

namespace HaltingLCS.AuxiliaryGap.GermFirstCenterGap

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits (Index manuscriptGeometry)
open HaltingLCSExtendGerm
open HaltingLCSExtendInput (Coordinates basisDigit)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendTraceGerm.ApproxRoots (coeff)
open HaltingLCSExtendWords.Base (BinaryAlgebra)
open CenterSignRounding CenterMarkovNormalized
open HaltingLCS.CenterWalk
open TracialMatrixQuotient (BSeq norm₂)
open TracialHilbertAction TracialDenseBounds
open ALTTracialTransition ALTTracialEnergy ALTMatrixSmoothing
open HaltingLCS.SpectralRoots
open HaltingLCS.SpectralRoots.SteinbergPresentation (Steinberg gen)
open GermFirstBlock
open scoped Topology BigOperators Matrix.Norms.Frobenius

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance binaryChar (S : Type) : CharP (BinaryAlgebra S) 2 :=
  ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance

variable {r : ℕ} {hr : 4 < r}
variable {D E₀ : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E₀ n)] [∀ n, Module (ZMod 2) (E₀ n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ} {S : Type}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E₀ (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (↑Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (↑Ω : Filter ℕ) D A.unit)


local notation "d" => amplifiedDim (dim := dim) (D := D)
local notation "L" => L2 d Ω

def firstQuotientRep : Steinberg (First r) (BinaryAlgebra S) →* QuotUnits d Ω :=
  (quotientAmplification dim (need (D := D)) Ω).comp (firstHom (A.extensionInput coords hunit))

def firstL2Rep : Steinberg (First r) (BinaryAlgebra S) →* L ≃ₗᵢ[ℂ] L :=
  (completedRep Ω d).comp (firstQuotientRep A coords hunit)

def firstProjection : L →L[ℂ] L :=
  HilbertFixedProjection.expectation (action d Ω (firstQuotientRep A coords hunit))

theorem firstProjection_fixed_eq (x : L) :
    firstProjection A coords hunit x =
      (HilbertSubgroupProjection.fixed (firstL2Rep A coords hunit) ⊤).starProjection x := by
  let V := action d Ω (firstQuotientRep A coords hunit)
  let π := firstL2Rep A coords hunit
  have he : HilbertFixedProjection.fixedSubspace (fun g => V g) =
      HilbertSubgroupProjection.fixed π ⊤ := by
    ext x
    rw [HilbertFixedProjection.mem_fixedSubspace_iff, HilbertSubgroupProjection.mem_fixed]
    exact ⟨fun h g _ => h g, fun h g => h g (Subgroup.mem_top _)⟩
  change (HilbertFixedProjection.fixedSubspace (fun g => V g)).starProjection x =
    (HilbertSubgroupProjection.fixed π ⊤).starProjection x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (le_of_eq he.symm) ((HilbertSubgroupProjection.fixed π ⊤).starProjection_apply_mem x)
  · intro w hw
    exact (HilbertSubgroupProjection.fixed π ⊤).starProjection_inner_eq_zero x w ((le_of_eq he) hw)

variable [Fact (4 < r)]
local instance : Nonempty (FirstPairs r) := firstPairs_nonempty (Fact.out : 4 < r)

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable [hDim : ∀ i : ℕ, Nonempty (Fin (amplifiedDim (dim := dim) (D := D) i))]
variable (atoms : ∀ i : ℕ, Atoms (J i) (Fin (amplifiedDim (dim := dim) (D := D) i)))
variable (hn : ∀ i j, (atoms i).p j ≠ 0)

abbrev W (i : ℕ) : J i → J i → ℝ :=
  CenterMarkovNormalized.w (atoms i) (rootsSample (firstRoots A) i)

abbrev hW : WeightedInvariant.Reversible (fun i => μ (atoms i)) (W A atoms) :=
  walkReversible atoms (rootsSample (firstRoots A))

abbrev hμ : ∀ i j, 0 < μ (atoms i) j := fun i => mass_positive (atoms i) (hn i)
abbrev hSum : ∀ i, ∑ j, μ (atoms i) j = 1 := fun i => μ_sum (atoms i)

abbrev coefficientL2 : Type :=
  WeightedInvariant.L2 (fun i => μ (atoms i)) (hW A atoms).mass_nonneg (hSum atoms) Ω

def energy (f : WeightedInvariant.BoundedSeq J) : ℝ :=
  let C := WeightedInvariant.completeClass _ (hW A atoms).mass_nonneg (hSum atoms) Ω f
  (1 - WeightedInvariant.completedWalk _ _ (hW A atoms) (hμ atoms hn) (hSum atoms) Ω).reApplyInnerSelf C

theorem energy_nonneg (f : WeightedInvariant.BoundedSeq J) : 0 ≤ energy A atoms hn f := by
  apply ge_of_tendsto' (WeightedInvariant.completed_energy_limit _ _ (hW A atoms) (hμ atoms hn) (hSum atoms) Ω f)
  intro i
  exact WeightedInvariant.dirichletSq_nonneg _ _ ((hW A atoms).edge_nonneg i)

theorem first_move_from_energy (f : WeightedInvariant.BoundedSeq J)
    (X : BSeq d) (hX : ∀ i, X.val i = formComplex (atoms i) (f.val i))
    (p : FirstPairs r) (a : ∀ i, D i) :
    ‖completedUnitIso Ω d (fun n => (firstRoots A n p (a n)).toMul) (dense d Ω X) - dense d Ω X‖ ≤
      Real.sqrt ((8 * (Fintype.card (FirstPairs r) : ℝ)) * energy A atoms hn f) := by
  let U : Units d := fun n => (firstRoots A n p (a n)).toMul
  let c : ℝ := 8 * Fintype.card (FirstPairs r)
  have hE : 0 ≤ c * energy A atoms hn f :=
    mul_nonneg (by positivity) (energy_nonneg A atoms hn f)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hE]
  have hL := (completed_displacement_limit Ω d U X).pow 2
  have hE := (WeightedInvariant.completed_energy_limit _ _ (hW A atoms) (hμ atoms hn) (hSum atoms) Ω f).const_mul c
  apply le_of_tendsto_of_tendsto hL hE
  apply Eventually.of_forall
  intro i
  have he : norm₂ d i (conjMap (U i) (X.val i) - X.val i) ^ 2 = rootEnergy (U i) (X.val i) := by
    rw [norm₂, ← comm_norm_eq_conj, rootEnergy, Fintype.card_fin]
  change norm₂ d i (conjMap (U i) (X.val i) - X.val i) ^ 2 ≤
    c * WeightedInvariant.dirichletSq (W A atoms i) (f.val i)
  rw [he, hX]
  let _ : FiniteDimensional (ZMod 2) (D i) := Module.Finite.of_fg_top ⟨Finset.univ, by simp⟩
  exact worst_root_dirichlet (atoms i) (Module.finBasis (ZMod 2) (D i)) (firstRoots A i)
    (f.val i) p (a i)

include hunit in
theorem first_projection_from_walk (f : WeightedInvariant.BoundedSeq J)
    (X : BSeq d) (hX : ∀ i, X.val i = formComplex (atoms i) (f.val i)) :
    ‖dense d Ω X - firstProjection A coords hunit (dense d Ω X)‖ ≤
      (144 * (r : ℝ)) * Real.sqrt ((8 * (Fintype.card (FirstPairs r) : ℝ)) * energy A atoms hn f) := by
  let ε := Real.sqrt ((8 * (Fintype.card (FirstPairs r) : ℝ)) * energy A atoms hn f)
  let A₀ := GermRootCoordinates.coefficientSpan coords
  have hq : 3 ≤ Fintype.card (First r) := by rw [ParabolicFromExtension.first_card]; omega
  have hTests (i j : First r) (hij : i ≠ j) (b : BinaryAlgebra S) (hb : b ∈ A₀) :
      ‖firstL2Rep A coords hunit (gen i j hij b) (dense d Ω X) - dense d Ω X‖ ≤ ε := by
    obtain ⟨b,rfl⟩ := hb
    obtain ⟨a,rfl⟩ := cls_surjective (↑Ω : Filter ℕ) D b
    have he := firstRoot_coordinate A coords hunit i j hij a
    change ‖completedRep Ω d
      (quotientAmplification dim (need (D := D)) Ω
        (firstHom (A.extensionInput coords hunit) (gen i j hij (coeff coords (cls (↑Ω : Filter ℕ) D a)))))
          (dense d Ω X) - dense d Ω X‖ ≤ ε
    rw [he]
    exact first_move_from_energy A atoms hn f X hX ⟨(i,j),hij⟩ a
  have h := (RootUniformGap.steinberg_uniform_gap_complex A₀ hq
    (GermRootCoordinates.coefficientSpan_one A coords hunit)
    (GermRootCoordinates.coefficientSpan_generates coords)
    (firstL2Rep A coords hunit) (dense d Ω X) ε (Real.sqrt_nonneg _) hTests).2
  rw [Submodule.starProjection_orthogonal_val, ParabolicFromExtension.first_card] at h
  rw [firstProjection_fixed_eq]
  exact h

end

end HaltingLCS.AuxiliaryGap.GermFirstCenterGap
