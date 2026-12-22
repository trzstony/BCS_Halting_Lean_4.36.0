module

public import Papers.LowTotalDegree.CutEnergyFunctional
import Mathlib.Tactic

/-! The low-energy convex domain and the mass/marginal data used in the closing comparison. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {n d ι I : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype d] [DecidableEq d]
  [Fintype ι] [Fintype I]

local notation "CM" => Matrix (n × n) (n × n) ℂ

lemma mass_add (C D : CM) : mass (C + D) = mass C + mass D := by
  simp only [mass, ofChoi_add, LinearMap.add_apply, trace_add, Complex.add_re, add_div]

lemma mass_convScale (c : ℝ) (C : CM) : mass (c • C) = c * mass C := by
  simp only [mass, rsmul, ofChoi_smul, LinearMap.smul_apply, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, mul_div_assoc]

lemma cutCorr_add' (S : Setup d ι) (V : Matrix d n ℂ) (C D : CM) :
    S.cutCorr V (C + D) = S.cutCorr V C + S.cutCorr V D := by
  simp only [Setup.cutCorr, ofChoi_add, LinearMap.add_apply, trace_add,
    Complex.add_re, mul_add, sum_add_distrib, add_div]

lemma cutCorr_convScale (S : Setup d ι) (V : Matrix d n ℂ) (c : ℝ) (C : CM) :
    S.cutCorr V (c • C) = c * S.cutCorr V C := by
  simp only [Setup.cutCorr, rsmul, ofChoi_smul, LinearMap.smul_apply, Matrix.mul_smul,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [← mul_div_assoc, Finset.mul_sum]
  exact congrArg (fun x : ℝ => x / Fintype.card n) (sum_congr rfl fun _ _ => by ring)

lemma cutEnergy_add' (S : Setup d ι) (V : Matrix d n ℂ) (C D : CM) :
    S.cutEnergy V (C + D) = S.cutEnergy V C + S.cutEnergy V D := by
  simp only [Setup.cutEnergy, mass_add, cutCorr_add']
  ring

lemma cutEnergy_convScale (S : Setup d ι) (V : Matrix d n ℂ) (c : ℝ) (C : CM) :
    S.cutEnergy V (c • C) = c * S.cutEnergy V C := by
  simp only [Setup.cutEnergy, mass_convScale, cutCorr_convScale]
  ring

/-- The nonempty low-energy domain, with the paper's two bistochastic marginals encoded by
self-adjointness and unitality. -/
def lowEnergyDomain (S : Setup d ι) (V : Matrix d n ℂ) (b : ℝ) : Set CM :=
  {C | C.PosSemidef ∧ IsSA C ∧ ofChoi C 1 = 1 ∧ S.cutEnergy V C ≤ b}

lemma lowEnergyDomain_KHyp (S : Setup d ι) (V : Matrix d n ℂ) (b : ℝ) :
    KHyp (lowEnergyDomain S V b) :=
  ⟨fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.2.2.1⟩

lemma lowEnergyDomain_convex (S : Setup d ι) (V : Matrix d n ℂ) (b : ℝ) :
    Convex ℝ (lowEnergyDomain S V b) := by
  intro C hC D hD a c ha hc hac
  change C.PosSemidef ∧ IsSA C ∧ ofChoi C 1 = 1 ∧ S.cutEnergy V C ≤ b at hC
  change D.PosSemidef ∧ IsSA D ∧ ofChoi D 1 = 1 ∧ S.cutEnergy V D ≤ b at hD
  refine ⟨(psd_real_smul hC.1 ha).add (psd_real_smul hD.1 hc),
    (isSA_real_smul hC.2.1 a).add (isSA_real_smul hD.2.1 c), ?_, ?_⟩
  · simp only [ofChoi_add, rsmul, ofChoi_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hC.2.2.1, hD.2.2.1, ← add_smul, ← Complex.ofReal_add, hac, Complex.ofReal_one, one_smul]
  · rw [cutEnergy_add', cutEnergy_convScale, cutEnergy_convScale]
    calc
      _ ≤ a * b + c * b :=
        add_le_add (mul_le_mul_of_nonneg_left hC.2.2.2 ha) (mul_le_mul_of_nonneg_left hD.2.2.2 hc)
      _ = b := by rw [← add_mul, hac, one_mul]

/-- A bistochastic CP map on either side of an arbitrary map preserves its mass. -/
lemma mass_two_unital {Φ : CM} (hΦ : IsSA Φ) (hOne : ofChoi Φ 1 = 1) (T : CM) :
    mass (comp (comp Φ T) Φ) = mass T := by
  unfold mass
  simp only [ofChoi_comp, LinearMap.comp_apply, hOne]
  have h := isHSSelfAdjoint_of_isSA hΦ 1 (ofChoi T 1)
  simpa only [conjTranspose_one, hOne, one_mul] using
    congrArg (fun z : ℂ => z.re / Fintype.card n) h

/-- The actual check preserves admissibility on the self-adjoint CP cone. -/
theorem iteratedCheck_adm {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) (hSq : ∀ i, (1 - Z i * Z i).PosSemidef)
    (hAdm : ChoiMap.Adm (averageCheckMap w Z)) {C : CM} (hC : C.PosSemidef)
    (hC1 : ChoiMap.Adm C) (r : ℕ) : ChoiMap.Adm (iteratedCheck w Z r C) := by
  have hBound := iteratedCheck_marginal hw hZ hSq hC r
  rw [← ofChoi_compPow] at hBound
  let T := compPow (averageCheckMap w Z) r
  have hp : T.PosSemidef := compPow_pos (averageCheckMap_pos hw Z) r
  have ht : ChoiMap.Adm T := compPow_adm (averageCheckMap_pos hw Z) hAdm r
  have hh := (isPositiveMap_ofChoi hp (1 - ofChoi C 1) hC1)
  rw [map_sub] at hh
  have hsum := (ht.add hh).add hBound
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at hsum
  exact hsum

/-- Scaling a subunital CP map by (1-alpha) leaves at least the requisite gap in its
missing identity marginal. -/
lemma scaled_defect_pos {Y : CM} (hY : ChoiMap.Adm Y) {α : ℝ} (hα₁ : α ≤ 1) :
    ((((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - ofChoi ((1 - α) • Y) 1).PosSemidef := by
  rw [rsmul, ofChoi_smul, LinearMap.smul_apply, ← smul_sub, ← rsmul]
  exact hY.smul (sub_nonneg.mpr hα₁)

end Papers.LowTotalDegree.Joint
