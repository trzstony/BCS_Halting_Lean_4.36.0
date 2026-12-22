module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRCodeSeparation
public import Papers.LowTotalDegree.BCSHalting.TracialCorrectedCode
public import Papers.LowTotalDegree.BCSHalting.CorrectedCodeLinearFamily
public import Papers.LowTotalDegree.BCSHalting.BinaryCoordinateStabilizer
import Mathlib.Tactic

/-! Exact BLR codewords and the root-tested binary module are the same.
A corrected sign determines the entire tuple at the coordinate basis,
and the tuple recovers the entire orbit by binary Gaussian elimination. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBLRModule

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows
open BinaryLinearElementary BinarySpanTransport BinaryCoordinateStabilizer
open TracialCenterHamming TracialHilbertAction TracialBinaryOrbit TracialBinaryCode
open TracialCenterInvariantL2 TracialUnitaryQuotient TracialCenterSignModule
open CorrectedCodeRootAction CorrectedCodeMatrixAction CorrectedCodeLinearFamily
open TracialInvariantSignCorrection Matrix.SpecialLinearGroup

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "S" => Signs dim Ω Z
local notation "M" => SignModule dim (Ω : Filter ℕ) Z
local notation "V" => Columns (I := I)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : V)

variable (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)

def action : elementary I A →* Module.End (ZMod 2) M := signAction dim Ω Z φ hPres

def modelRoots (hCard : 4 ≤ Fintype.card I) : Roots I A M :=
  roots (action dim Ω Z φ hPres) hCard

omit [Fintype I] in
theorem basis_ne_zero (i : I) : e[i] ≠ 0 := by
  intro h
  have he := congrFun h i
  exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using he)

omit [CharP A 2] in
theorem action_sign (g : elementary I A) (x : S) :
    (action dim Ω Z φ hPres g (Additive.ofMul x)).toMul =
      conjugateSign dim Ω Z φ hPres g x := rfl

theorem extend_basis (u : I → M) (i : I) : extend u e[i] = u i := by
  rw [extend_split u e[i] i]
  have h : (∑ k ∈ Finset.univ.erase i, e[i] k • u k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1, zero_smul]
  rw [h, Pi.single_eq_same, one_smul, zero_add]

theorem binarySL_transvection (i j : I) (hij : i ≠ j) (b : ZMod 2) :
    binarySL (A := A) (transvection hij b) = root i j hij (scalarEmbedding b) :=
  Subtype.ext (binaryUnits_transvection i j hij b)

theorem toLin_transvection (i j : I) (hij : i ≠ j) (b : ZMod 2) (v : V) :
    (transvection hij b).toLin' v = Function.update v i (v i + b * v j) := by
  rw [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, transvection_coe]
  rw [add_mulVec, one_mulVec, single_mulVec]
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Pi.add_apply, Function.update_self]
  · simp only [Pi.add_apply, Function.update_of_ne hk, Pi.zero_apply, add_zero]

theorem binaryGL_transvection (i j : I) (hij : i ≠ j) (b : ZMod 2) :
    binaryGL (A := A) (FiniteMatrixSpecialization.transvectionUnit i j hij b) =
      root i j hij (scalarEmbedding b) := by
  change binarySL (A := A) (unitToSL _) = _
  have h : unitToSL (FiniteMatrixSpecialization.transvectionUnit i j hij b) =
      transvection hij b := Subtype.ext (transvection_coe hij b).symm
  rw [h, binarySL_transvection]

theorem binarySL_equivariant (hCard : 4 ≤ Fintype.card I) (u : I → M)
    (hu : Good (modelRoots dim Ω Z φ hPres hCard) u) (L : SpecialLinearGroup I (ZMod 2)) (v : V) :
    action dim Ω Z φ hPres (binarySL L) (extend u v) = extend u (L.toLin' v) := by
  let P (Q : SpecialLinearGroup I (ZMod 2)) : Prop :=
    ∀ w : V, action dim Ω Z φ hPres (binarySL Q) (extend u w) = extend u (Q.toLin' w)
  have hOne : P 1 := by
    intro w
    rw [map_one, map_one, map_one]
    rfl
  have hMul (Q R : SpecialLinearGroup I (ZMod 2)) (hQ : P Q) (hR : P R) : P (Q * R) := by
    intro w
    rw [map_mul, map_mul, map_mul]
    change action dim Ω Z φ hPres (binarySL Q)
      (action dim Ω Z φ hPres (binarySL R) (extend u w)) = extend u (Q.toLin' (R.toLin' w))
    rw [hR, hQ]
  have hTrans (i j : I) (hij : i ≠ j) (b : ZMod 2) : P (transvection hij b) := by
    intro w
    by_cases hb : b = 0
    · subst b
      rw [transvection_coeff_zero]
      exact hOne w
    · rw [binary_eq_one_of_ne_zero _ hb, binarySL_transvection, map_one,
        toLin_transvection, one_mul]
      have he := equivariant_unit (modelRoots dim Ω Z φ hPres hCard) u hu w i j hij
      change (roots (action dim Ω Z φ hPres) hCard).act i j 1 (extend u w) = _ at he
      rwa [roots_apply _ _ i j hij] at he
  have hList (L : List (TransvectionStruct I (ZMod 2))) :
      P (L.map TransvectionStruct.toSpecialLinearGroup).prod := by
    induction L with
    | nil => exact hOne
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, t.toSpecialLinearGroup_def]
      exact hMul _ _ (hTrans t.i t.j t.hij t.c) ih
  obtain ⟨L₁, L₂, d, hd, hL⟩ := exists_list_transvec_mul_diagonal_mul_list_transvec L
  have hd1 (i : I) : d i = 1 := binary_eq_one_of_ne_zero _ (diagonal_neZero d hd i)
  have hDiag : Matrix.SpecialLinearGroup.mk (Matrix.diagonal d) hd = 1 := by
    apply Subtype.ext
    simp [show d = fun _ => 1 from funext hd1]
  have h : P L := by
    rw [hL, hDiag, mul_one]
    exact hMul _ _ (hList L₁) (hList L₂)
  exact h v

theorem binaryGL_equivariant (hCard : 4 ≤ Fintype.card I) (u : I → M)
    (hu : Good (modelRoots dim Ω Z φ hPres hCard) u)
    (L : (Matrix I I (ZMod 2))ˣ) (v : V) :
    action dim Ω Z φ hPres (binaryGL L) (extend u v) = extend u (linearOfUnit L v) := by
  have h : (unitToSL L).toLin' v = linearOfUnit L v := by
    rw [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, linearOfUnit_apply]
    rfl
  rw [← h]
  exact binarySL_equivariant dim Ω Z φ hPres hCard u hu (unitToSL L) v

variable (hCard : 4 ≤ Fintype.card I)

abbrev Code := code (modelRoots dim Ω Z φ hPres hCard)

def signAt (i : I) (c : Code dim Ω Z φ hPres hCard) : S := (c.val i).toMul

theorem fixed_signAt (i : I) (c : Code dim Ω Z φ hPres hCard) :
    Fixed dim Ω Z φ e[i] (signAt dim Ω Z φ hPres hCard i c) := by
  intro g hg
  rw [line_fixColumn] at hg
  have h := (good_iff_column_invariants (action dim Ω Z φ hPres) hCard c.val).mp c.property
  exact congrArg (fun z : M => z.toMul.val) (h.1 i g hg)

theorem orbit_signAt (i : I) (c : Code dim Ω Z φ hPres hCard) (v : V) :
    orbit dim Ω Z φ hPres (basis_ne_zero i) (signAt dim Ω Z φ hPres hCard i c) v =
      (extend c.val v).toMul := by
  let hb := basis_ne_zero i
  by_cases hv : v = 0
  · subst v
    rw [orbit_zero, map_zero]
    rfl
  · let Q := columnMatrix hb v hv
    have hQ := columnMatrix_spec hb v hv
    rw [orbit_of_transport dim Ω Z φ hPres hb _
      (fixed_signAt dim Ω Z φ hPres hCard i c) Q hQ]
    have h := binaryGL_equivariant dim Ω Z φ hPres hCard c.val c.property Q e[i]
    rw [hQ, extend_basis] at h
    exact congrArg (fun z : M => z.toMul) h


omit [CharP A 2] in
theorem signAt_injective (i : I) :
    Function.Injective (signAt dim Ω Z φ hPres hCard i) := by
  intro c d h
  apply evaluate_injective (modelRoots dim Ω Z φ hPres hCard) i
  exact congrArg Additive.ofMul h

theorem orbit_signAt_add (i : I) (c : Code dim Ω Z φ hPres hCard) (v w : V) :
    orbit dim Ω Z φ hPres (basis_ne_zero i) (signAt dim Ω Z φ hPres hCard i c) v *
      orbit dim Ω Z φ hPres (basis_ne_zero i) (signAt dim Ω Z φ hPres hCard i c) w =
      orbit dim Ω Z φ hPres (basis_ne_zero i) (signAt dim Ω Z φ hPres hCard i c) (v + w) := by
  rw [orbit_signAt, orbit_signAt, orbit_signAt, map_add]
  rfl

theorem unit_transvection_basis (i j : I) (hij : i ≠ j) :
    linearOfUnit (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)) e[j] =
      e[j] + e[i] := by
  have he : unitToSL (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)) =
      transvection hij (1 : ZMod 2) := Subtype.ext (transvection_coe hij 1).symm
  have h : (unitToSL (FiniteMatrixSpecialization.transvectionUnit i j hij
      (1 : ZMod 2))).toLin' e[j] = e[j] + e[i] := by
    rw [he, toLin_transvection, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hij, zero_add]
    funext k
    by_cases hk : k = i
    · subst k
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_same, zero_add]
    · rw [Function.update_of_ne hk, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]
  exact h

set_option maxHeartbeats 900000 in
-- The actual binary orbit supplies all of the root-tested coordinates.
def codeOfSign (k : I) (s : S) (hs : Fixed dim Ω Z φ e[k] s)
    (hAdd : ∀ v w : V, orbit dim Ω Z φ hPres (basis_ne_zero k) s v *
      orbit dim Ω Z φ hPres (basis_ne_zero k) s w =
      orbit dim Ω Z φ hPres (basis_ne_zero k) s (v + w)) :
    Code dim Ω Z φ hPres hCard := by
  let f := orbit dim Ω Z φ hPres (basis_ne_zero k) s
  refine ⟨fun i => Additive.ofMul (f e[i]), ?_⟩
  apply good_of_column_invariants (action dim Ω Z φ hPres) hCard
  · intro i g hg
    have h := orbit_fixed dim Ω Z φ hPres (basis_ne_zero k) s hs e[i]
    rw [Fixed, line_fixColumn] at h
    exact congrArg Additive.ofMul (Subtype.ext (h g hg))
  · intro i j hij
    let Q := FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)
    have hq : binaryGL (A := A) Q = root i j hij 1 := by
      rw [binaryGL_transvection, map_one]
    have he := orbit_covariant dim Ω Z φ hPres (basis_ne_zero k) s hs Q e[j]
    rw [hq, unit_transvection_basis, ← hAdd] at he
    exact congrArg Additive.ofMul he

theorem signAt_codeOfSign (k : I) (s : S) (hs : Fixed dim Ω Z φ e[k] s)
    (hAdd : ∀ v w : V, orbit dim Ω Z φ hPres (basis_ne_zero k) s v *
      orbit dim Ω Z φ hPres (basis_ne_zero k) s w =
      orbit dim Ω Z φ hPres (basis_ne_zero k) s (v + w)) :
    signAt dim Ω Z φ hPres hCard k (codeOfSign dim Ω Z φ hPres hCard k s hs hAdd) = s :=
  orbit_base dim Ω Z φ hPres (basis_ne_zero k) s hs


omit [CharP A 2] in
def signCode (i : I) : Multiplicative (Code dim Ω Z φ hPres hCard) →* S where
  toFun c := signAt dim Ω Z φ hPres hCard i c.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

omit [CharP A 2] in
theorem signAt_op (a : A) (c : Code dim Ω Z φ hPres hCard) {i j : I} (hij : i ≠ j) :
    signAt dim Ω Z φ hPres hCard i (representation (modelRoots dim Ω Z φ hPres hCard) a c) =
      conjugateSign dim Ω Z φ hPres (root i j hij a) (signAt dim Ω Z φ hPres hCard j c) *
        signAt dim Ω Z φ hPres hCard j c := by
  have h := matrix_representation_evaluate (action dim Ω Z φ hPres) hCard a c hij
  let x : S := signAt dim Ω Z φ hPres hCard j c
  have hh : x * x = 1 := Subtype.ext (sign_square dim (Ω : Filter ℕ) Z x.property)
  have hn : -(Additive.ofMul x : M) = Additive.ofMul x :=
    neg_eq_of_add_eq_zero_left (congrArg Additive.ofMul hh)
  change (representation (modelRoots dim Ω Z φ hPres hCard) a c).val i =
    action dim Ω Z φ hPres (root i j hij a) (Additive.ofMul x) - Additive.ofMul x at h
  rw [sub_eq_add_neg, hn] at h
  exact congrArg (fun m : M => m.toMul) h

end Papers.LowTotalDegree.BCSHalting.TracialBLRModule
