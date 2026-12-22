module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm
import Mathlib.Tactic

/-! In the selected corners of Section 7 polar factors need not be
coordinatewise additive. Their vanishing normalized additivity errors
give additive roots only *after* passing to the corner quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendCornerGerm

open Filter Topology BaseRestrictionGap SlofstraSixRows
open HaltingLCSExtendGerm HaltingLCSExtendSplits HaltingLCSExtendInput
open HaltingLCSExtendWords.Base
open HaltingLCSExtendTraceGerm (Target)
open scoped commutatorElement

variable {ι I : Type} (ω : Filter ι) (dim : ι → ℕ)
  (D E : ι → Type) [∀ n, AddCommGroup (D n)] [∀ n, Module (ZMod 2) (D n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
  (K : Geometry I)

/-- Input to the second algebraic extension after polar compression and
normalization by the selected corner traces. These are errors on finite
unitaries, not assumed identities in the corner ultraproduct. -/
structure CornerRoots where
  T : ∀ n, I → I → E n → U (Fin (dim n))
  includeD : ∀ n, D n →ₗ[ZMod 2] E n
  beta : ∀ n, D n →ₗ[ZMod 2] D n →ₗ[ZMod 2] E n
  unit : ∀ n, D n
  unit_left : ∀ n a, beta n (unit n) a = includeD n a
  unit_right : ∀ n a, beta n a (unit n) = includeD n a
  zero_defect : ∀ i j, Tendsto (fun n => hsDistance (T n i j 0) 1) ω (𝓝 0)
  add_defect : ∀ i j (a b : ∀ n, E n),
    Tendsto (fun n => hsDistance (T n i j (a n + b n)) (T n i j (a n) * T n i j (b n)))
      ω (𝓝 0)
  comm_defect : ∀ i j k l (a b : ∀ n, E n), K.Allowed i j → K.Allowed k l →
    Compatible i j k l →
    Tendsto (fun n => hsDistance
      (T n i j (a n) * T n k l (b n)) (T n k l (b n) * T n i j (a n))) ω (𝓝 0)
  prod_defect : ∀ i j k (a b : ∀ n, D n), K.Allowed i j → K.Allowed j k → i ≠ k →
    Tendsto (fun n => hsDistance ⁅T n i j (includeD n (a n)), T n j k (includeD n (b n))⁆
      (T n i k (beta n (a n) (b n)))) ω (𝓝 0)

namespace CornerRoots

variable {ω dim D E K} (A : CornerRoots ω dim D E K)

def sectionRoot (i j : I) : ((n : ι) → E n) →+ Additive (Target ω dim) where
  toFun a := Additive.ofMul (TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (a n)))
  map_zero' := Additive.toMul.injective ((TracialUnitaryQuotient.q_eq_one_iff ω dim _).mpr
    (A.zero_defect i j))
  map_add' a b := by
    apply Additive.toMul.injective
    change TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (a n + b n)) =
      TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (a n)) *
        TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (b n))
    rw [← map_mul]
    exact (TracialUnitaryQuotient.q_eq_iff ω dim _ _).mpr (A.add_defect i j a b)

def root (i j : I) : CoeffGerm ω E →+ Additive (Target ω dim) :=
  QuotientAddGroup.lift (eventuallyZero ω E).toAddSubgroup (A.sectionRoot i j) (by
    intro a ha
    apply Additive.toMul.injective
    change TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (a n)) = 1
    apply (TracialUnitaryQuotient.q_eq_one_iff ω dim _).mpr
    apply (A.zero_defect i j).congr'
    filter_upwards [ha] with n hn
    rw [hn])

@[simp] theorem root_cls (i j : I) (a : ∀ n, E n) :
    (A.root i j (cls ω E a)).toMul =
      TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (a n)) := rfl

theorem root_commute {i j k l : I} (hij : K.Allowed i j) (hkl : K.Allowed k l)
    (hc : Compatible i j k l) (a b : CoeffGerm ω E) :
    Commute (A.root i j a).toMul (A.root k l b).toMul := by
  obtain ⟨x, rfl⟩ := cls_surjective ω E a
  obtain ⟨y, rfl⟩ := cls_surjective ω E b
  simp only [root_cls]
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  exact (TracialUnitaryQuotient.q_eq_iff ω dim _ _).mpr
    (A.comm_defect i j k l x y hij hkl hc)

theorem root_product {i j k : I} (hij : K.Allowed i j) (hjk : K.Allowed j k)
    (hik : i ≠ k) (a b : CoeffGerm ω D) :
    ⁅(A.root i j (mapGerm ω D E A.includeD a)).toMul,
      (A.root j k (mapGerm ω D E A.includeD b)).toMul⁆ =
      (A.root i k (betaGerm ω D E A.beta a b)).toMul := by
  obtain ⟨x, rfl⟩ := cls_surjective ω D a
  obtain ⟨y, rfl⟩ := cls_surjective ω D b
  simp only [mapGerm_cls, betaGerm_cls, root_cls, ← map_commutatorElement]
  exact (TracialUnitaryQuotient.q_eq_iff ω dim _ _).mpr
    (A.prod_defect i j k x y hij hjk hik)

/-- The same coefficient germs and chosen basis can be used in the
full-space and selected-corner applications. -/
def extensionInput {S : Type}
    (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω D)
    (hunit : coords (basisDigit none) = cls ω D A.unit) :
    Input K S (CoeffGerm ω E) (Target ω dim) where
  X := A.root
  includeD := (mapGerm ω D E A.includeD).comp coords.toLinearMap
  beta a b := betaGerm ω D E A.beta (coords a) (coords b)
  unit_left a := by
    change betaGerm ω D E A.beta (coords (basisDigit none)) (coords a) =
      mapGerm ω D E A.includeD (coords a)
    rw [hunit, betaGerm_unit_left ω D E A.includeD A.beta A.unit A.unit_left]
  unit_right a := by
    change betaGerm ω D E A.beta (coords a) (coords (basisDigit none)) =
      mapGerm ω D E A.includeD (coords a)
    rw [hunit, betaGerm_unit_right ω D E A.includeD A.beta A.unit A.unit_right]
  commute i j k l a b hij hkl hc := A.root_commute hij hkl hc a b
  product i j k a b hij hjk hik := A.root_product hij hjk hik (coords a) (coords b)

theorem root_kill (i j : I) (a : ∀ n, E n)
    (h : Tendsto (fun n => hsDistance (A.T n i j (a n)) 1) ω (𝓝 0)) :
    (A.root i j (cls ω E a)).toMul = 1 := by
  rw [root_cls, TracialUnitaryQuotient.q_eq_one_iff]
  exact h

theorem root_survives [NeBot ω] (i j : I) (a : ∀ n, E n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in ω, c ≤ hsDistance (A.T n i j (a n)) 1) :
    (A.root i j (cls ω E a)).toMul ≠ 1 := by
  rw [root_cls]
  exact TracialUnitaryQuotient.survives ω dim _ hc h

variable {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω D)
  (hunit : coords (basisDigit none) = cls ω D A.unit)

theorem gate_transfer {i j : I} (hij : K.Allowed i j)
    (a b c : ∀ n, D n)
    (h : ∀ᶠ n in ω, A.beta n (a n) (b n) = A.includeD n (c n)) :
    let P := A.extensionInput coords hunit
    let x := coords.symm (cls ω D a)
    let y := coords.symm (cls ω D b)
    let z := coords.symm (cls ω D c)
    (P.toBase.poly hij (first x * first y)).toMul = (P.toBase.poly hij (first z)).toMul := by
  dsimp only
  apply (A.extensionInput coords hunit).gate_transfer hij
  change betaGerm ω D E A.beta (coords (coords.symm (cls ω D a)))
    (coords (coords.symm (cls ω D b))) =
    mapGerm ω D E A.includeD (coords (coords.symm (cls ω D c)))
  simpa only [LinearEquiv.apply_symm_apply, betaGerm_cls, mapGerm_cls, cls_eq_iff] using h

theorem extend_cls {i j : I} (hij : K.Allowed i j) (a : ∀ n, D n) :
    ((A.extensionInput coords hunit).toBase.poly hij (first (coords.symm (cls ω D a)))).toMul =
      TracialUnitaryQuotient.q ω dim (fun n => A.T n i j (A.includeD n (a n))) := by
  rw [Input.agrees_first]
  change (A.root i j (mapGerm ω D E A.includeD (coords (coords.symm (cls ω D a))))).toMul = _
  rw [LinearEquiv.apply_symm_apply, mapGerm_cls, A.root_cls]

theorem extend_kill {i j : I} (hij : K.Allowed i j) (a : ∀ n, D n)
    (h : Tendsto (fun n => hsDistance (A.T n i j (A.includeD n (a n))) 1) ω (𝓝 0)) :
    ((A.extensionInput coords hunit).toBase.poly hij (first (coords.symm (cls ω D a)))).toMul =
      1 := by
  rw [A.extend_cls, TracialUnitaryQuotient.q_eq_one_iff]
  exact h

theorem extend_survives [NeBot ω] {i j : I} (hij : K.Allowed i j) (a : ∀ n, D n)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in ω, c ≤ hsDistance (A.T n i j (A.includeD n (a n))) 1) :
    ((A.extensionInput coords hunit).toBase.poly hij (first (coords.symm (cls ω D a)))).toMul ≠
      1 := by
  rw [A.extend_cls]
  exact TracialUnitaryQuotient.survives ω dim _ hc h

theorem extend_conj (U₀ : TracialUnitaryQuotient.Seqs dim) (σ : I → I)
    (hσ : ∀ i j, K.Allowed i j → K.Allowed (σ i) (σ j))
    (hU : ∀ i j (a : ∀ n, D n), K.Allowed i j →
      Tendsto (fun n => hsDistance
        (U₀ n * A.T n i j (A.includeD n (a n)) * (U₀ n)⁻¹)
        (A.T n (σ i) (σ j) (A.includeD n (a n)))) ω (𝓝 0))
    {i j : I} (hij : K.Allowed i j) (u : BinaryAlgebra S) :
    MulAut.conj (TracialUnitaryQuotient.q ω dim U₀)
      ((A.extensionInput coords hunit).toBase.poly hij u).toMul =
      ((A.extensionInput coords hunit).toBase.poly (hσ i j hij) u).toMul := by
  apply (A.extensionInput coords hunit).equivariant
    (MulAut.conj (TracialUnitaryQuotient.q ω dim U₀)).toMonoidHom σ hσ
  intro k l x hkl
  obtain ⟨a, ha⟩ := cls_surjective ω D (coords x)
  change MulAut.conj (TracialUnitaryQuotient.q ω dim U₀)
    (A.root k l (mapGerm ω D E A.includeD (coords x))).toMul =
    (A.root (σ k) (σ l) (mapGerm ω D E A.includeD (coords x))).toMul
  rw [← ha, mapGerm_cls, A.root_cls, A.root_cls, MulAut.conj_apply,
      ← map_inv, ← map_mul, ← map_mul]
  exact (TracialUnitaryQuotient.q_eq_iff ω dim _ _).mpr (hU k l a hkl)

end CornerRoots

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendCornerGerm
