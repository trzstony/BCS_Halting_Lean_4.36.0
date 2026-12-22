module

public import Papers.LowTotalDegree.RevisedTensor.PartialModes
public import Papers.LowTotalDegree.RevisedTensor.PowerClosure
import Mathlib.Tactic

/-! Convert small loss on one product power into the separate-label success floor. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N H S G : Type*} [Fintype Q] [Fintype A] [Fintype N] [Fintype H]
  [Fintype S] [Fintype G] [Nonempty A]

omit [Fintype G] [Nonempty A] in
theorem rectPointLoss_power [DecidableEq N] [DecidableEq H]
    (l : CommonBlockLaw S Q) (M : Q → A → Matrix N N ℂ) (B : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hB : ∀ x, Comparison.IsPOVM (B x))
    (Z : Matrix N H ℂ) (hn : (Zᴴ * Z).trace.re = 1) (n : ℕ) :
    rectPointLoss (lawPower l n).point (effectPower M n) (matrixPower Z n) (effectPower B n) =
      1 - (1 - rectPointLoss l.point M Z B) ^ n := by
  have him : (Zᴴ * Z).trace.im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg).2.symm
  have htr : (Zᴴ * Z).trace = 1 :=
    Complex.ext (hn.trans Complex.one_re.symm) (him.trans Complex.one_im.symm)
  rw [rectPointLoss, rectPointLoss, matrixPower_trace, htr, one_pow, Complex.one_re,
    power_point_success l M B hM hB Z n]
  simp only [sub_sub_cancel]

omit [Fintype G] [Nonempty A] in
theorem matrixPower_normalized (Z : Matrix N H ℂ) (hn : (Zᴴ * Z).trace.re = 1) (n : ℕ) :
    ((matrixPower Z n)ᴴ * matrixPower Z n).trace.re = 1 := by
  have him : (Zᴴ * Z).trace.im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg).2.symm
  have htr : (Zᴴ * Z).trace = 1 :=
    Complex.ext (hn.trans Complex.one_re.symm) (him.trans Complex.one_im.symm)
  rw [matrixPower_trace, htr, one_pow, Complex.one_re]

theorem povm_decidable_transport {I K : Type*}
    (B : I → Matrix K K ℂ) {d e : DecidableEq K} {i j : Fintype I}
    (hB : @Comparison.IsPOVM K d I i B) : @Comparison.IsPOVM K e I j B := by
  rw [show e = d from Subsingleton.elim _ _, show j = i from Subsingleton.elim _ _]
  exact hB

theorem filtered_sum_decidable_transport {I K : Type*} [Fintype I] [AddCommMonoid K]
    (f : I → K) (q : I → Prop) (d e : DecidablePred q) :
    (∑ i ∈ @Finset.filter I q d univ, f i) = ∑ i ∈ @Finset.filter I q e univ, f i := by
  rw [show d = e from Subsingleton.elim _ _]

private theorem sum_fintype_transport {I K : Type*} [AddCommMonoid K]
    (F : I → K) {d e : Fintype I} :
    (∑ i ∈ d.elems, F i) = ∑ i ∈ e.elems, F i := by
  rw [show d = e from Subsingleton.elim _ _]

set_option maxHeartbeats 700000 in
-- The upper bound is against the actual separate labels output by postprocessing.
open scoped Classical in
theorem actual_power_threshold
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s)) (hcoll : law.HasCollision f)
    (M : Q → A → Matrix N N ℂ) (N' : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (Z : Matrix N H ℂ) (ht : (Zᴴ * Z).trace.re = 1)
    (Y : Matrix H H ℂ) (hY : Y.PosSemidef)
    (hle : ∀ g, (Y - tableOperator law.point M Z g).PosSemidef) (n : ℕ)
    (hd : 1 - (1 - rectPointLoss law.point M Z N') ^ n ≤ cutoff) :
    cutoff ≤ Y.trace.re ^ n := by
  let l := lawPower law n
  let U := matrixPower Z n
  let C := effectPower B n
  let R := effectPower M n
  let R' := effectPower N' n
  have hd' : rectPointLoss l.point R U R' ≤ (1 / 100000 : ℝ) ^ 8 / 32 := by
    rw [rectPointLoss_power law M N' hM hN Z ht n]
    convert hd using 1 ; norm_num [cutoff]
  have hc (s : PowerIndex S n) :
      @Comparison.IsPOVM _ (fun a b => Classical.propDecidable (a = b)) _ _ (C s) :=
    povm_decidable_transport _ (effectPower_povm B hB n s)
  have hr (x : PowerIndex Q n) :
      @Comparison.IsPOVM _ (fun a b => Classical.propDecidable (a = b)) _ _ (R x) :=
    povm_decidable_transport _ (effectPower_povm M hM n x)
  have hr' (x : PowerIndex Q n) :
      @Comparison.IsPOVM _ (fun a b => Classical.propDecidable (a = b)) _ _ (R' x) :=
    povm_decidable_transport _ (effectPower_povm N' hN n x)
  have ha (x : PowerIndex Q n) (a : PowerIndex A n) :
      (∑ s, (l.marginal s x : ℂ) •
        ∑ g ∈ @Finset.filter _ (fun g => evalPower f n s x g = a)
          (fun g => Classical.propDecidable _) univ, C s g) = (l.point x : ℂ) • R x a := by
    have hh := power_average law f B M havg n x a
    refine Eq.trans (sum_congr rfl fun s _ => congrArg ((l.marginal s x : ℂ) • ·) ?_) hh
    exact filtered_sum_decidable_transport (C s) _ _ _
  obtain ⟨P, hP, hm, hs⟩ := partial_table_rectangular l (evalPower f n) C hc
    (lawPower_collision law f hcoll n) R R' hr hr' ha U (matrixPower_normalized Z ht n) hd'
  obtain ⟨k, hk⟩ := partial_to_separate n l.point l.point_nonneg l.point_total M hM U P
    (povm_decidable_transport _ hP)
  have ht' := collective_power_postprocess_le (tableOperator law.point M Z) Y
    (tableOperator_psd law.point law.point_nonneg M (fun x a => (hM x).1 a) Z) hY hle n k P
      (povm_decidable_transport _ hP)
  have hsc (o : Option (PowerIndex Q n → PowerIndex A n)) :
      rectTableScore l.point R U (separateEval n (k o)) (P o) =
        (P o * labelOperatorPower (tableOperator law.point M Z) n (k o)).trace.re := by
    rw [← labelOperatorPower_table law M Z n (k o)]
    exact (tableOperator_moment l.point R U (separateEval n (k o)) (P o)).symm
  dsimp only [R] at hsc
  simp only [hsc] at hk
  have hcut : cutoff = (1 / 100000 : ℝ) ^ 8 / 32 := by norm_num [cutoff]
  have hm' : (1 / 100000 : ℝ) ^ 8 / 16 ≤ ∑ g, (Uᴴ * U * P (some g)).trace.re :=
    hm.trans_eq (sum_fintype_transport _)
  have hs' : (3 / 4 : ℝ) * (∑ g, (Uᴴ * U * P (some g)).trace.re) ≤
      ∑ g, rectTableScore l.point (effectPower M n) U g (P (some g)) := by
    calc
      _ = (3 / 4 : ℝ) * _ := congrArg ((3 / 4 : ℝ) * ·) (sum_fintype_transport _)
      _ ≤ _ := hs
      _ = _ := sum_fintype_transport _
  have ht'' : (∑ o, (P o * labelOperatorPower (tableOperator law.point M Z) n (k o)).trace.re) ≤
      Y.trace.re ^ n := (sum_fintype_transport _).trans_le ht'
  let mass := ∑ g, (Uᴴ * U * P (some g)).trace.re
  let score := ∑ g, rectTableScore l.point (effectPower M n) U g (P (some g))
  let out := ∑ o, (P o * labelOperatorPower (tableOperator law.point M Z) n (k o)).trace.re
  have hmid : 2 * score - mass ≤ out := by
    calc
      _ = _ := congrArg₂ (· - ·) (congrArg (2 * ·) (sum_fintype_transport _))
        (sum_fintype_transport _)
      _ ≤ _ := hk
      _ = _ := sum_fintype_transport _
  change (1 / 100000 : ℝ) ^ 8 / 16 ≤ mass at hm'
  change (3 / 4 : ℝ) * mass ≤ score at hs'
  change out ≤ Y.trace.re ^ n at ht''
  rw [hcut]
  linarith only [hm', hs', hmid, ht'']

end Papers.LowTotalDegree.RevisedTensor
