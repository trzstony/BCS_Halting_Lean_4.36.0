import Section8OrbitTransport
import Section8RootModuleReuse
import Papers.LowTotalDegree.BCSHalting.BinaryBLRRows
import Mathlib.Tactic

/-! Transport the exact binary code predicate to the previous generic
Good-column module. This is the discrete equivariance part of §8, not
a new proof of the invariant-defect contraction. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8CodeIdentification

open Papers.LowTotalDegree.BCSHalting
open AbstractBinarySpanAngle AbstractColumnStabilizer RootSystem
open BinaryAdaptedCoordinates BinarySpanTransport BinaryFrameTransitivity
open Section8OrbitTransport CorrectedCodeRootAction
open Matrix.SpecialLinearGroup BinaryLinearElementary

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
variable (ρ : G →* Module.End (ZMod 2) M)

open Classical in
def canonicalTransports {base : Col I} (hb : base ≠ 0) : Transports base where
  mat a := if a = base then 1 else if h : a = 0 then 1 else
    (nonzero_transitive hb h).choose
  map_reference a ha := by
    by_cases he : a = base
    · subst a
      simpa only [ite_true] using linearOfUnit_one base
    · simpa only [ite_eq_right he,dite_eq_right ha] using (nonzero_transitive hb ha).choose_spec
  at_reference := by simp

/-- The exact independent-pair identity at the references is the
whole additive orbit-code identity, by the already checked binary
frame transitivity theorem. -/
theorem additive_of_reference {base b : Col I} (T : Transports base) (hb : base ≠ 0)
    (x : M) (hx : FixedAt B ρ base x)
    (hAB : LinearIndependent (ZMod 2) ![base,b])
    (hRef : orbit B ρ T x (base+b) = orbit B ρ T x base + orbit B ρ T x b) :
    ∀ v w : Col I, orbit B ρ T x (v+w) = orbit B ρ T x v + orbit B ρ T x w := by
  intro v w
  by_cases hv : v = 0
  · rw [hv,zero_add,orbit_zero,zero_add]
  by_cases hw : w = 0
  · rw [hw,add_zero,orbit_zero,add_zero]
  by_cases hvw : v = w
  · subst w
    rw [BinaryBLRRows.add_self,orbit_zero]
    have h : ∀ m : M, m + m = 0 := by
      intro m
      rw [← two_smul ℕ, ← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]
    rw [h]
  · obtain ⟨N,hN⟩ := frame_transitive ![base,b] ![v,w]
      hAB (independent_pair_of_distinct hv hw hvw)
    have hV : linearOfUnit N base = v := hN 0
    have hW : linearOfUnit N b = w := hN 1
    have hVW : linearOfUnit N (base+b) = v+w := by rw [map_add,hV,hW]
    have h := congrArg (ρ (B.hom N)) hRef
    rwa [map_add, orbit_covariant B ρ T hb x hx N (base+b),
      orbit_covariant B ρ T hb x hx N base, orbit_covariant B ρ T hb x hx N b,
      hV,hW,hVW] at h

theorem line_basis (i : I) :
    line (Pi.single i (1 : ZMod 2)) = coordinateSpan ({i} : Set I) := by
  rw [coordinateSpan_basis]
  have he : (Set.range fun j : ({i} : Set I) => (Pi.single j.val 1 : Col I)) =
      {Pi.single i 1} := by
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      have hj : j.val = i := j.property
      simp [hj]
    · rintro (rfl : v = Pi.single i 1)
      exact ⟨⟨i,rfl⟩,rfl⟩
  rw [he]
  rfl

theorem actual_line_basis_stabilizer (i : I) :
    spanStabilizer B (line (Pi.single i (1 : ZMod 2))) = outside (A := A) ({i} : Set I) := by
  rw [line_basis]
  have he : (linearOfUnit (1 : BinGL I)).toLinearMap = LinearMap.id :=
    LinearMap.ext linearOfUnit_one
  have hh : (coordinateSpan ({i} : Set I)).map (linearOfUnit (1 : BinGL I)).toLinearMap =
      coordinateSpan {i} := by rw [he,Submodule.map_id]
  rw [spanStabilizer_eq_of_transport B _ _ 1 hh,map_one]
  have hm : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id _ := by ext g; simp
  rw [hm,Subgroup.map_id]

theorem unit_transvection_on_column (i j : I) (hij : i ≠ j) :
    linearOfUnit (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2))
      (Pi.single j (1 : ZMod 2)) = Pi.single j 1 + Pi.single i 1 := by
  have he : unitToSL (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)) =
      transvection hij (1 : ZMod 2) := Subtype.ext (transvection_coe hij 1).symm
  change (unitToSL (FiniteMatrixSpecialization.transvectionUnit i j hij
      (1 : ZMod 2))).toLin' (Pi.single j (1 : ZMod 2)) = _
  rw [he,Matrix.SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply,transvection_coe,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq, Pi.single_eq_same, one_mul, one_smul]

theorem good_columns_of_additive_orbit (hI : 4 ≤ Fintype.card I)
    {base : Col I} (T : Transports base) (hb : base ≠ 0) (x : M)
    (hx : FixedAt B ρ base x)
    (hAdd : ∀ v w : Col I, orbit B ρ T x (v+w) = orbit B ρ T x v + orbit B ρ T x w) :
    Good (Section8RootModuleReuse.roots (A := A) ρ hI)
      (fun i : I => orbit B ρ T x (Pi.single i (1 : ZMod 2))) := by
  constructor
  · intro i j k hij hkj a
    change Section8RootModuleReuse.actionRoot (A := A) ρ i j a (orbit B ρ T x (Pi.single k 1)) = _
    rw [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij]
    apply orbit_fixed B ρ T hb x hx
    rw [actual_line_basis_stabilizer B k]
    exact outside_of_root hij (fun hj => hkj (Set.mem_singleton_iff.mp hj).symm) a
  · intro i j hij
    change Section8RootModuleReuse.actionRoot (A := A) ρ i j 1 (orbit B ρ T x (Pi.single j 1)) = _
    rw [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij]
    have hh := orbit_covariant B ρ T hb x hx
      (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)) (Pi.single j 1)
    rwa [B.root_one,unit_transvection_on_column,hAdd] at hh

/-- Insert a corrected sign at a coordinate reference into the
checked exact module. The inserted coordinate equals the input. -/
theorem exact_code_of_reference (hI : 4 ≤ Fintype.card I) (i : I) (b : Col I)
    (T : Transports (Pi.single i (1 : ZMod 2))) (x : M)
    (hx : FixedAt B ρ (Pi.single i (1 : ZMod 2)) x)
    (hAB : LinearIndependent (ZMod 2) ![(Pi.single i (1 : ZMod 2) : Col I),b])
    (hRef : orbit B ρ T x (Pi.single i 1+b) =
      orbit B ρ T x (Pi.single i 1) + orbit B ρ T x b) :
    ∃ u : code (Section8RootModuleReuse.roots (A := A) ρ hI),
      evaluate (Section8RootModuleReuse.roots (A := A) ρ hI) i u = x := by
  have hb : (Pi.single i (1 : ZMod 2) : Col I) ≠ 0 := by
    intro h
    have hh := congrFun h i
    simp only [Pi.single_eq_same,Pi.zero_apply,one_ne_zero] at hh
  let hGood := good_columns_of_additive_orbit B ρ hI T hb x hx
    (additive_of_reference B ρ T hb x hx hAB hRef)
  refine ⟨⟨fun j => orbit B ρ T x (Pi.single j 1),hGood⟩,?_⟩
  exact orbit_base B ρ T hb x

end HaltingLCS.SpectralRoots.Section8CodeIdentification
