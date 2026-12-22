import Section8Correction
import BinarySpecialLinearLift
import Papers.LowTotalDegree.BCSHalting.CorrectedCodeLinearFamily

/-! The exactly corrected reference signs and the actual-root module
are the same code, via evaluation. Binary Gaussian elimination is only
used to verify equivariance of the binary lift, not to factor the
tracial representation through an elementary matrix group over A. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8CodeBijection

open Filter Matrix Matrix.SpecialLinearGroup
open Papers.LowTotalDegree.BCSHalting
open BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary
open CorrectedCodeRootAction CorrectedCodeLinearFamily RootSystem
open AbstractBinarySpanAngle AbstractColumnStabilizer
open Section8CodeIdentification
open CenterSignRounding TracialUnitaryQuotient TracialCenterSignModule
open TracialCenterInvariantL2 Section8TracialOrbit Section8Correction

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))

local notation "V" => Columns (I := I)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : V)
local notation "SL" => SpecialLinearGroup I (ZMod 2)

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
variable (ρ : G →* Module.End (ZMod 2) M)

theorem extend_basis (x : I → M) (i : I) : extend x e[i] = x i := by
  rw [extend_split x e[i] i]
  have h : (∑ k ∈ Finset.univ.erase i, e[i] k • x k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1, zero_smul]
  rw [h, Pi.single_eq_same, one_smul, zero_add]

def liftSL : SL →* G := B.hom.comp (SpecialLinearGroup.toGL (n := I) (R := ZMod 2))

theorem liftSL_transvection (i j : I) (hij : i ≠ j) :
    liftSL B (transvection hij (1 : ZMod 2)) = root i j hij (1 : A) := by
  have he : (SpecialLinearGroup.toGL (transvection hij (1 : ZMod 2))) =
      FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2) :=
    Units.ext (transvection_coe hij 1)
  change B.hom (SpecialLinearGroup.toGL _) = _
  rw [he, B.root_one]

theorem toLin_transvection (i j : I) (hij : i ≠ j) (c : ZMod 2) (v : V) :
    (transvection hij c).toLin' v = Function.update v i (v i + c * v j) := by
  rw [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, transvection_coe]
  rw [add_mulVec, one_mulVec, single_mulVec]
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Pi.add_apply, Function.update_self]
  · simp only [Pi.add_apply, Function.update_of_ne hk, Pi.zero_apply, add_zero]

theorem binary_equivariant (hCard : 4 ≤ Fintype.card I)
    (x : I → M) (hx : Good (Section8RootModuleReuse.roots (A := A) ρ hCard) x)
    (L : (Matrix I I (ZMod 2))ˣ) (v : V) :
    ρ (B.hom L) (extend x v) = extend x (linearOfUnit L v) := by
  let P (Q : SL) : Prop :=
    ∀ w : V, ρ (liftSL B Q) (extend x w) = extend x (Q.toLin' w)
  have hOne : P 1 := by
    intro w
    rw [map_one, map_one, map_one]
    rfl
  have hMul (Q R : SL) (hQ : P Q) (hR : P R) : P (Q * R) := by
    intro w
    rw [map_mul, map_mul, map_mul]
    change ρ (liftSL B Q) (ρ (liftSL B R) (extend x w)) = extend x (Q.toLin' (R.toLin' w))
    rw [hR,hQ]
  have hTrans (i j : I) (hij : i ≠ j) (c : ZMod 2) : P (transvection hij c) := by
    intro w
    by_cases hc : c = 0
    · subst c
      rw [transvection_coeff_zero]
      exact hOne w
    · rw [binary_eq_one_of_ne_zero _ hc, liftSL_transvection, toLin_transvection, one_mul]
      have he := equivariant_unit (Section8RootModuleReuse.roots (A := A) ρ hCard) x hx w i j hij
      change Section8RootModuleReuse.actionRoot (A := A) ρ i j 1 (extend x w) = _ at he
      rwa [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij] at he
  have hList (L' : List (TransvectionStruct I (ZMod 2))) :
      P (L'.map TransvectionStruct.toSpecialLinearGroup).prod := by
    induction L' with
    | nil => exact hOne
    | cons t L' ih =>
      rw [List.map_cons, List.prod_cons, t.toSpecialLinearGroup_def]
      exact hMul _ _ (hTrans t.i t.j t.hij t.c) ih
  let Q := unitToSL L
  obtain ⟨L₁, L₂, d, hd, hL⟩ := exists_list_transvec_mul_diagonal_mul_list_transvec Q
  have hd1 (i : I) : d i = 1 := binary_eq_one_of_ne_zero _ (diagonal_neZero d hd i)
  have hDiag : Matrix.SpecialLinearGroup.mk (Matrix.diagonal d) hd = 1 := by
    apply Subtype.ext
    simp [show d = fun _ => 1 from funext hd1]
  have h : P Q := by
    rw [hL, hDiag, mul_one]
    exact hMul _ _ (hList L₁) (hList L₂)
  have hTo : SpecialLinearGroup.toGL Q = L := Units.ext rfl
  have hLin : Q.toLin' v = linearOfUnit L v := by
    rw [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, linearOfUnit_apply]
    rfl
  have he := h v
  change ρ (B.hom (SpecialLinearGroup.toGL Q)) (extend x v) = extend x (Q.toLin' v) at he
  rwa [hTo,hLin] at he

theorem coordinate_fixed (hCard : 4 ≤ Fintype.card I)
    (x : I → M) (hx : Good (Section8RootModuleReuse.roots (A := A) ρ hCard) x) (i : I) :
    Section8OrbitTransport.FixedAt B ρ e[i] (x i) := by
  intro g hg
  change g ∈ spanStabilizer B (Section8OrbitTransport.line e[i]) at hg
  rw [actual_line_basis_stabilizer B i] at hg
  exact Subgroup.closure_induction (k := {g : G | ∃ (j k : I) (hjk : j ≠ k)
    (_ : k ∉ ({i} : Set I)) (a : A), g = root j k hjk a}) (p := fun g _ => ρ g (x i) = x i)
    (fun _ ⟨j,k,hjk,hki,a,h⟩ => by
      rw [h]
      have hf := hx.fixed j k i hjk (fun hik => hki (Set.mem_singleton_iff.mpr hik.symm)) a
      change Section8RootModuleReuse.actionRoot (A := A) ρ j k a (x i) = _ at hf
      rwa [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ j k hjk] at hf)
    (by rw [map_one]; rfl)
    (fun g k _ _ hg hk => by rw [map_mul,mul_apply_eq_comp,hk,hg])
    (fun g _ hg => by
      calc
        ρ g⁻¹ (x i) = ρ g⁻¹ (ρ g (x i)) := by rw [hg]
        _ = _ := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl) hg

theorem orbit_coordinate (hCard : 4 ≤ Fintype.card I)
    (x : I → M) (hx : Good (Section8RootModuleReuse.roots (A := A) ρ hCard) x)
    (i : I) (v : V) :
    Section8OrbitTransport.orbit B ρ (transports (basis_ne_zero i)) (x i) v = extend x v := by
  by_cases hv : v = 0
  · rw [hv,Section8OrbitTransport.orbit_zero,map_zero]
  · let T := transports (basis_ne_zero i)
    have hT := T.map_reference v hv
    rw [Section8OrbitTransport.orbit_of_transport B ρ T (basis_ne_zero i) _
      (coordinate_fixed B ρ hCard x hx i) (T.mat v) hT]
    have h := binary_equivariant B ρ hCard x hx (T.mat v) e[i]
    rwa [extend_basis,hT] at h

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "S" => Signs dim Ω Z
local notation "ρₛ" => signAction dim (Ω : Filter ℕ) Z φ hPres
local notation "R[" hCard "]" => Section8RootModuleReuse.roots (A := A) ρₛ hCard

/-- Degree one reference evaluation identifies the manuscript's exact
sign code with the already checked root-presentation module. -/
theorem code_bijection (hCard : 4 ≤ Fintype.card I) (i : I) :
    Function.Injective (fun x : code (R[hCard]) => (evaluate (R[hCard]) i x).toMul) ∧
    Set.range (fun x : code (R[hCard]) => (evaluate (R[hCard]) i x).toMul) =
      {a : S | Code B dim Ω Z φ hPres (basis_ne_zero i) a} := by
  refine ⟨fun x y h => evaluate_injective (R[hCard]) i (congrArg Additive.ofMul h),?_⟩
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    have hFix := coordinate_fixed B ρₛ hCard x.val x.property i
    refine ⟨(fixedAt_iff B dim Ω Z φ hPres _ _).1 hFix,?_⟩
    intro v w
    have h (t : V) : orbit B dim Ω Z φ hPres (basis_ne_zero i) (x.val i).toMul t =
        (extend x.val t).toMul := congrArg Additive.toMul (orbit_coordinate B ρₛ hCard x.val x.property i t)
    change orbit B dim Ω Z φ hPres (basis_ne_zero i) (x.val i).toMul v *
      orbit B dim Ω Z φ hPres (basis_ne_zero i) (x.val i).toMul w =
      orbit B dim Ω Z φ hPres (basis_ne_zero i) (x.val i).toMul (v+w)
    rw [h,h,h,map_add]
    rfl
  · rintro ⟨hFix,hAdd⟩
    let T := transports (basis_ne_zero i)
    let z : SignModule dim (Ω : Filter ℕ) Z := Additive.ofMul a
    have hF := (fixedAt_iff B dim Ω Z φ hPres _ _).2 hFix
    have hA (v w : V) : Section8OrbitTransport.orbit B ρₛ T z (v+w) =
        Section8OrbitTransport.orbit B ρₛ T z v + Section8OrbitTransport.orbit B ρₛ T z w :=
      (hAdd v w).symm
    let x : code (R[hCard]) := ⟨fun j => Section8OrbitTransport.orbit B ρₛ T z e[j],
      good_columns_of_additive_orbit B ρₛ hCard T (basis_ne_zero i) z hF hA⟩
    exact ⟨x,congrArg Additive.toMul (Section8OrbitTransport.orbit_base B ρₛ T (basis_ne_zero i) z)⟩

omit [DecidableEq I] in
/-- The abstract module operation has the exact multiplicative
formula used to define the finite operation in Step 10. -/
theorem signAt_root_op (hCard : 4 ≤ Fintype.card I) (a : A) (x : code (R[hCard]))
    {i j : I} (hij : i ≠ j) :
    (evaluate (R[hCard]) i (representation (R[hCard]) a x)).toMul =
      TracialInvariantSignCorrection.conjugateSign dim Ω Z φ hPres (root i j hij a)
        ((evaluate (R[hCard]) j x).toMul) * ((evaluate (R[hCard]) j x).toMul) := by
  have h := Section8RootModuleReuse.representation_evaluate (A := A) ρₛ hCard a x hij
  let z := evaluate (R[hCard]) j x
  have hsq : z.toMul * z.toMul = 1 := Subtype.ext (sign_square dim (Ω : Filter ℕ) Z z.toMul.property)
  have hn : -z = z := neg_eq_of_add_eq_zero_left (congrArg Additive.ofMul hsq)
  change evaluate (R[hCard]) i (representation (R[hCard]) a x) = ρₛ (root i j hij a) z - z at h
  rw [sub_eq_add_neg, hn] at h
  exact congrArg Additive.toMul h

end HaltingLCS.SpectralRoots.Section8CodeBijection
