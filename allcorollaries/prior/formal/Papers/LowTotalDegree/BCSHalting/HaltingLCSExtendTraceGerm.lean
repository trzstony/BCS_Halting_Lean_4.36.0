module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendGerm
public import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendInput
public import Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
import Mathlib.Tactic

/-! First application of the abstract elementary extension: transport
coordinatewise additive root maps into the tracial unitary quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm

open Filter Topology SlofstraSixRows BaseRestrictionGap
open HaltingLCSExtendGerm HaltingLCSExtendSplits HaltingLCSExtendInput
open HaltingLCSExtendWords.Base
open scoped commutatorElement

variable {ι I : Type} (ω : Filter ι) (dim : ι → ℕ)
variable (D E : ι → Type)
  [∀ n, AddCommGroup (D n)] [∀ n, Module (ZMod 2) (D n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable (K : Geometry I)

abbrev Target := TracialUnitaryQuotient.GroupQuotient ω dim

/-- Exact coordinate family, with discrepancy hypotheses in normalized
Hilbert–Schmidt distance, not assumed equations in the limit group. The
commutation/product hypotheses are the sequence-valued specializations
of uniformity in the first application at the full corner. -/
structure ApproxRoots where
  T : ∀ n, I → I → (E n →+ Additive (U (Fin (dim n))))
  includeD : ∀ n, D n →ₗ[ZMod 2] E n
  beta : ∀ n, D n →ₗ[ZMod 2] D n →ₗ[ZMod 2] E n
  unit : ∀ n, D n
  unit_left : ∀ n a, beta n (unit n) a = includeD n a
  unit_right : ∀ n a, beta n a (unit n) = includeD n a
  comm_defect : ∀ i j k l (a b : ∀ n, E n), K.Allowed i j → K.Allowed k l →
    Compatible i j k l →
    Tendsto (fun n => hsDistance
      ((T n i j (a n)).toMul * (T n k l (b n)).toMul)
      ((T n k l (b n)).toMul * (T n i j (a n)).toMul)) ω (𝓝 0)
  prod_defect : ∀ i j k (a b : ∀ n, D n), K.Allowed i j → K.Allowed j k → i ≠ k →
    Tendsto (fun n => hsDistance
      ⁅(T n i j (includeD n (a n))).toMul, (T n j k (includeD n (b n))).toMul⁆
      (T n i k (beta n (a n) (b n))).toMul) ω (𝓝 0)

namespace ApproxRoots

variable {ω dim D E K} (A : ApproxRoots ω dim D E K)

def sequenceRoot (i j : I) : ((n : ι) → E n) →+ Additive (TracialUnitaryQuotient.Seqs dim) where
  toFun a := Additive.ofMul fun n => (A.T n i j (a n)).toMul
  map_zero' := by
    apply Additive.toMul.injective
    funext n
    change (A.T n i j 0).toMul = 1
    rw [map_zero]
    rfl
  map_add' a b := by
    apply Additive.toMul.injective
    funext n
    change (A.T n i j (a n + b n)).toMul =
      (A.T n i j (a n)).toMul * (A.T n i j (b n)).toMul
    rw [map_add]
    rfl

def quotientOfSection (i j : I) : ((n : ι) → E n) →+ Additive (Target ω dim) :=
  (TracialUnitaryQuotient.q ω dim).toAdditive.comp (A.sequenceRoot i j)

/-- A change on a small set gives the same tracial ultraproduct image.
Thus the representative is selected by the algebraic equivalence law
rather than by any arbitrary choice of coefficient representatives. -/
def root (i j : I) : CoeffGerm ω E →+ Additive (Target ω dim) :=
  QuotientAddGroup.lift (eventuallyZero ω E).toAddSubgroup (A.quotientOfSection i j) (by
    intro a ha
    change (A.quotientOfSection i j) a = 0
    apply Additive.toMul.injective
    change TracialUnitaryQuotient.q ω dim (fun n => (A.T n i j (a n)).toMul) = 1
    apply (TracialUnitaryQuotient.q_eq_one_iff ω dim _).mpr
    have he : (fun n => hsDistance (A.T n i j (a n)).toMul 1) =ᶠ[ω] fun _ => 0 := by
      filter_upwards [ha] with n hn
      rw [hn, map_zero]
      exact TracialUnitaryQuotient.distance_self 1
    exact tendsto_const_nhds.congr' he.symm)

@[simp] theorem root_cls (i j : I) (a : ∀ n, E n) :
    (A.root i j (cls ω E a)).toMul =
      TracialUnitaryQuotient.q ω dim (fun n => (A.T n i j (a n)).toMul) := rfl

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

/-- Basis choices for the first germ space are the only additional input
to the abstract elementary extension. -/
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

/-- The relator-killing premise remains an estimate on coordinate unitary
assignments, and produces an exact root relation in the quotient. -/
theorem root_kill (i j : I) (a : ∀ n, E n)
    (h : Tendsto (fun n => hsDistance (A.T n i j (a n)).toMul 1) ω (𝓝 0)) :
    (A.root i j (cls ω E a)).toMul = 1 := by
  rw [root_cls, TracialUnitaryQuotient.q_eq_one_iff]
  exact h

theorem root_survives [NeBot ω] (i j : I) (a : ∀ n, E n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in ω, c ≤ hsDistance (A.T n i j (a n)).toMul 1) :
    (A.root i j (cls ω E a)).toMul ≠ 1 := by
  rw [root_cls]
  exact TracialUnitaryQuotient.survives ω dim _ hc h

/-- The coefficient unit is nonzero in the algebraic quotient, so a basis
with that unit exists without an extra basis-existence hypothesis. -/
theorem exists_extension_coordinates [NeBot ω] (hu : ∀ᶠ n in ω, A.unit n ≠ 0) :
    ∃ S : Type, ∃ coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω D,
      coords (basisDigit none) = cls ω D A.unit :=
  exists_coordinates _ (unit_survives ω D A.unit hu)

variable {S : Type}
  (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω D)
  (hunit : coords (basisDigit none) = cls ω D A.unit)

/-- The linear inclusion of the original coefficient germs into the new
free algebra. This is not a ring map for the input multiplication. -/
def coeff : CoeffGerm ω D →ₗ[ZMod 2] BinaryAlgebra S :=
  first.comp coords.symm.toLinearMap

theorem coeff_injective : Function.Injective (coeff coords) :=
  first_injective.comp coords.symm.injective

theorem coeff_generates :
    Algebra.adjoin (ZMod 2) (Set.range (coeff coords)) = ⊤ := by
  have h : Set.range (coeff coords) = Set.range (first (S := S)) := by
    ext x
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨coords.symm a, ha⟩
    · rintro ⟨b, hb⟩
      use coords b
      change first (coords.symm (coords b)) = x
      simpa only [LinearEquiv.symm_apply_apply] using hb
  rw [h, first_generates]

def extend {i j : I} (hij : K.Allowed i j) : BinaryAlgebra S →+ Additive (Target ω dim) :=
  (A.extensionInput coords hunit).toBase.poly hij

include hunit in
theorem coeff_unit : coeff coords (cls ω D A.unit) = 1 := by
  rw [← hunit]
  change first (coords.symm (coords (basisDigit none))) = 1
  rw [LinearEquiv.symm_apply_apply, first_unit]

theorem extend_commute {i j k l : I} (hij : K.Allowed i j) (hkl : K.Allowed k l)
    (hc : Compatible i j k l) (u v : BinaryAlgebra S) :
    Commute (A.extend coords hunit hij u).toMul (A.extend coords hunit hkl v).toMul :=
  (A.extensionInput coords hunit).toBase.poly_commute hij hkl hc u v

theorem extend_product {i j k : I} (hij : K.Allowed i j) (hjk : K.Allowed j k)
    (hik : i ≠ k) (u v : BinaryAlgebra S) :
    ⁅(A.extend coords hunit hij u).toMul, (A.extend coords hunit hjk v).toMul⁆ =
      (A.extend coords hunit (K.allowed_trans hij hjk hik) (u * v)).toMul :=
  (A.extensionInput coords hunit).toBase.poly_product hij hjk hik u v

theorem extend_coeff {i j : I} (hij : K.Allowed i j) (a : CoeffGerm ω D) :
    (A.extend coords hunit hij (coeff coords a)).toMul =
      (A.root i j (mapGerm ω D E A.includeD a)).toMul := by
  rw [show coeff coords a = first (coords.symm a) from rfl, extend, Input.agrees_first]
  change (A.root i j (mapGerm ω D E A.includeD (coords (coords.symm a)))).toMul = _
  rw [LinearEquiv.apply_symm_apply]

theorem extend_beta {i j : I} (hij : K.Allowed i j) (a b : CoeffGerm ω D) :
    (A.extend coords hunit hij (coeff coords a * coeff coords b)).toMul =
      (A.root i j (betaGerm ω D E A.beta a b)).toMul := by
  rw [show coeff coords a = first (coords.symm a) from rfl,
    show coeff coords b = first (coords.symm b) from rfl, extend, Input.agrees_beta]
  change (A.root i j (betaGerm ω D E A.beta (coords (coords.symm a))
    (coords (coords.symm b)))).toMul = _
  simp only [LinearEquiv.apply_symm_apply]

/-- Equation (gate) holds even if the coordinate identities hold only on
a large set, without identifying a product of free polynomials with a
linear coefficient in the free algebra. -/
theorem extend_gate {i j : I} (hij : K.Allowed i j) (a b c : ∀ n, D n)
    (h : ∀ᶠ n in ω, A.beta n (a n) (b n) = A.includeD n (c n)) :
    (A.extend coords hunit hij (coeff coords (cls ω D a) * coeff coords (cls ω D b))).toMul =
      (A.extend coords hunit hij (coeff coords (cls ω D c))).toMul := by
  rw [A.extend_beta, A.extend_coeff, betaGerm_cls, mapGerm_cls,
    (cls_eq_iff ω E _ _).mpr h]

theorem extend_kill {i j : I} (hij : K.Allowed i j) (a : ∀ n, D n)
    (h : Tendsto (fun n => hsDistance (A.T n i j (A.includeD n (a n))).toMul 1) ω (𝓝 0)) :
    (A.extend coords hunit hij (coeff coords (cls ω D a))).toMul = 1 := by
  rw [A.extend_coeff, mapGerm_cls]
  exact A.root_kill i j _ h

theorem extend_survives [NeBot ω] {i j : I} (hij : K.Allowed i j) (a : ∀ n, D n)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in ω, c ≤ hsDistance (A.T n i j (A.includeD n (a n))).toMul 1) :
    (A.extend coords hunit hij (coeff coords (cls ω D a))).toMul ≠ 1 := by
  rw [A.extend_coeff, mapGerm_cls]
  exact A.root_survives i j _ hc h

/-- Realize the same free-algebra root family as units of the actual bounded
matrix quotient, not merely as abstract group elements. -/
def matrixExtend {i j : I} (hij : K.Allowed i j) :
    BinaryAlgebra S →+ Additive (TracialMatrixQuotient.RingQuotient dim ω)ˣ :=
  (TracialQuotientAction.embedUnits dim ω).toAdditive.comp (A.extend coords hunit hij)

theorem matrixExtend_cls {i j : I} (hij : K.Allowed i j) (a : ∀ n, D n) :
    (((A.matrixExtend coords hunit hij (coeff coords (cls ω D a))).toMul :
      (TracialMatrixQuotient.RingQuotient dim ω)ˣ) :
      TracialMatrixQuotient.RingQuotient dim ω) =
      TracialMatrixQuotient.q dim ω (TracialMatrixQuotient.unitaryMatrix dim
        (fun n => (A.T n i j (A.includeD n (a n))).toMul)) := by
  change (TracialQuotientAction.embedUnits dim ω
    (A.extend coords hunit hij (coeff coords (cls ω D a))).toMul).val = _
  rw [A.extend_coeff, mapGerm_cls, A.root_cls, TracialQuotientAction.embedUnits_mk]
  rfl

theorem extend_conj (U : TracialUnitaryQuotient.Seqs dim) (σ : I → I)
    (hσ : ∀ i j, K.Allowed i j → K.Allowed (σ i) (σ j))
    (hU : ∀ i j (a : ∀ n, D n), K.Allowed i j →
      Tendsto (fun n => hsDistance
        (U n * (A.T n i j (A.includeD n (a n))).toMul * (U n)⁻¹)
        (A.T n (σ i) (σ j) (A.includeD n (a n))).toMul) ω (𝓝 0))
    {i j : I} (hij : K.Allowed i j) (u : BinaryAlgebra S) :
    MulAut.conj (TracialUnitaryQuotient.q ω dim U) (A.extend coords hunit hij u).toMul =
      (A.extend coords hunit (hσ i j hij) u).toMul := by
  apply (A.extensionInput coords hunit).equivariant
    (MulAut.conj (TracialUnitaryQuotient.q ω dim U)).toMonoidHom σ hσ
  intro k l x hkl
  obtain ⟨a, ha⟩ := cls_surjective ω D (coords x)
  change MulAut.conj (TracialUnitaryQuotient.q ω dim U)
    (A.root k l (mapGerm ω D E A.includeD (coords x))).toMul =
    (A.root (σ k) (σ l) (mapGerm ω D E A.includeD (coords x))).toMul
  rw [← ha, mapGerm_cls, A.root_cls, A.root_cls, MulAut.conj_apply,
      ← map_inv, ← map_mul, ← map_mul]
  exact (TracialUnitaryQuotient.q_eq_iff ω dim _ _).mpr (hU k l a hkl)

end ApproxRoots

variable {ω dim D E K}

/-- The finite table identities are estimates on coordinate assignments.
They do not assume an exact representation of the table in the limit. Only
the permutation subgroup, not all of the table group, permutes indices. -/
structure ApproxIndexTable (A : ApproxRoots ω dim D E K)
    (Λ Pm : Type) [Group Λ] [Group Pm] where
  permEmbed : Pm →* Λ
  σ : Pm →* Equiv.Perm I
  allowed : ∀ g i j, K.Allowed i j → K.Allowed (σ g i) (σ g j)
  U : Λ → TracialUnitaryQuotient.Seqs dim
  one_defect : Tendsto (fun n => hsDistance (U 1 n) 1) ω (𝓝 0)
  mul_defect : ∀ g h, Tendsto (fun n => hsDistance (U (g * h) n) (U g n * U h n))
    ω (𝓝 0)
  conj_defect : ∀ g i j (a : ∀ n, D n), K.Allowed i j →
      Tendsto (fun n => hsDistance
        (U (permEmbed g) n * (A.T n i j (A.includeD n (a n))).toMul * (U (permEmbed g) n)⁻¹)
        (A.T n (σ g i) (σ g j) (A.includeD n (a n))).toMul) ω (𝓝 0)

namespace ApproxIndexTable

variable {A : ApproxRoots ω dim D E K} {Λ Pm : Type} [Group Λ] [Group Pm]
  (P : ApproxIndexTable A Λ Pm)

def hom : Λ →* Target ω dim :=
  TracialUnitaryQuotient.ofAsymptoticMul ω dim P.U P.one_defect P.mul_defect

theorem extend_conj {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω D)
    (hunit : coords (basisDigit none) = cls ω D A.unit) (g : Pm)
    {i j : I} (hij : K.Allowed i j) (u : BinaryAlgebra S) :
    MulAut.conj (P.hom (P.permEmbed g)) (A.extend coords hunit hij u).toMul =
      (A.extend coords hunit (P.allowed g i j hij) u).toMul :=
  A.extend_conj coords hunit (P.U (P.permEmbed g)) (P.σ g) (P.allowed g)
    (P.conj_defect g) hij u

/-- An elementary table label agrees with the extended root at the unit. -/
theorem extend_unit {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω D)
    (hunit : coords (basisDigit none) = cls ω D A.unit) (g : Λ)
    {i j : I} (hij : K.Allowed i j)
    (h : Tendsto (fun n => hsDistance (P.U g n)
      (A.T n i j (A.includeD n (A.unit n))).toMul) ω (𝓝 0)) :
    P.hom g = (A.extend coords hunit hij (ApproxRoots.coeff coords (cls ω D A.unit))).toMul := by
  rw [A.extend_coeff, mapGerm_cls, A.root_cls]
  exact (TracialUnitaryQuotient.q_eq_iff ω dim _ _).mpr h

end ApproxIndexTable

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm
