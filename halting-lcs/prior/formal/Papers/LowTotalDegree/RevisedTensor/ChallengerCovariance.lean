module

public import Papers.LowTotalDegree.RevisedTensor.StateProbes
import Mathlib.Tactic

/-! The higher challenger's list covariance, with all path multiplicities. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I]

theorem checkPathReflect_involutive {Q A : Type*} {I : Type*}
    {r : I → I} (hr : Function.Involutive r) (n : ℕ) :
    Function.Involutive (checkPathReflect (Q := Q) (A := A) r n) := by
  induction n with
  | zero =>
    intro j
    change (ULift.up (r (r j.down)) : CheckPath Q A I 0) = j
    rw [hr]
    rfl
  | succ n ih =>
    intro j
    change (j.1, j.2.1, checkPathReflect r n (checkPathReflect r n j.2.2)) = j
    rw [ih]
    rfl

/-- Exchange the two original input positions while preserving the entire history. -/
def pairPathSwap {Q A I : Type*} (n : ℕ) :
    CheckPath Q A (I × I) n ≃ CheckPath Q A (I × I) n :=
  Function.Involutive.toPerm (checkPathReflect (fun z : I × I => (z.2, z.1)) n)
    (checkPathReflect_involutive (r := fun z : I × I => (z.2, z.1)) (fun (_ : I × I) => rfl) n)

theorem checkedPairGram_real {Q A : Type*} [Fintype Q] [Fintype A]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {R : Matrix N N ℂ} (hR : R.IsHermitian) (n : ℕ) :
    listGram e (checkedListPower p L (fun ij : I × I => challengerPair W R ij.1 ij.2) n) ∈
      realCovariance I := by
  refine listGram_real e he _ (pairPathSwap n) ?_
  intro j
  exact checkedListPower_reflection p L (fun z : I × I => challengerPair W R z.1 z.2)
    (fun z => (z.2, z.1))
    (fun z => (challengerPair_reflect W hR hW z.1 z.2).symm) n j

set_option maxHeartbeats 650000 in
-- Identify the three list statistics with those of the Gram on the faithful support.
open scoped Classical in
theorem checkedChallenger_feasible {Q A S G : Type*}
    [Fintype Q] [Fintype A] [Fintype S] [Fintype G]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (e W : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hc : (X * X - ∑ i, W i * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ (1 / 100000 : ℝ) ^ 2) :
    let A₀ := ∑ i, W i * W i
    let R := challengerRoot A₀ (X * X) (1 / 100000)
    let U := checkedListPower law.point
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
      (fun j : I × I => challengerPair W R j.1 j.2) 90
    let Y := listGram e U
    Y ∈ listCovariances e (X * X) (blockCovarianceDefect e law.point M) (1 / 100000) ∧
      A₀.trace.re - 991 * (1 / 100000 : ℝ) ^ 2 ≤ Y.trace.re := by
  classical
  let A₀ := ∑ i, W i * W i
  let R := challengerRoot A₀ (X * X) (1 / 100000)
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let Z (j : I × I) := challengerPair W R j.1 j.2
  let U := checkedListPower law.point L Z 90
  let Y := listGram e U
  have hbd := challengerPair_bounds W hW hX ht hc (s := 1 / 100000) (by norm_num)
  have hl : (X * X - ∑ j, Z j * (Z j)ᴴ).PosSemidef := by
    simpa only [Fintype.sum_prod_type, Z] using hbd.1
  have hr : (X * X - ∑ j, (Z j)ᴴ * Z j).PosSemidef := by
    simpa only [Fintype.sum_prod_type, Z] using hbd.2.1
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by
    simp only [K, CFC.sqrt_mul_sqrt_self _ ((hM x).1 _).nonneg, (hM x).2]
  have hm := checkedListPower_marginals law.point law.point_nonneg law.point_total K hK hK1
    hX Z hl hr 90
  have h90 := checkedChallenger_ninety law f B hB hcoll M hM havg W hW hX ht hc hδ hd
  have hR : R.IsHermitian := (challengerRoot_psd A₀ (X * X) (1 / 100000)).isHermitian
  change Y ∈ listCovariances e (X * X) _ _ ∧ _ ≤ Y.trace.re
  refine ⟨⟨checkedPairGram_real e he law.point L W hW hR 90, ?_, ?_⟩, ?_⟩
  · simp only [Y, listGram_marginal e he hexp]
    exact hm.2
  · simp only [Y, listGram_defect law.point M e he hexp]
    exact h90.1.le
  · simp only [Y, listGram_mass e he hexp]
    exact h90.2


/-- The actual state-relative domains instantiate singular-challenger
minimax, and the rank-one state challenger forces the mass lower bound. -/
theorem select_state_covariances [DecidableEq I] [DecidableEq N]
    {Q A : Type*} [Fintype Q] [Fintype A] (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsq : ∀ x a, K x a * K x a = M x a)
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 4) (hδ : blockDefect p M X ≤ s ^ 2) :
    let D := (listCovariances e (X * X) (blockCovarianceDefect e p M) s).prod
      (testCovariances (stateProbe e (X * X)))
    ∃ t ∈ D, t.1.PosDef ∧ t.2.PosDef ∧ 1 - s ≤ covMass e t.1 ∧
      ∀ q ∈ D, -2 * s ≤ covarianceObjective e X⁻¹ s q t := by
  let sD := listCovariances e (X * X) (blockCovarianceDefect e p M) s
  let tD := testCovariances (stateProbe e (X * X))
  let D := sD.prod tD
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  obtain ⟨lam, _, href, hP, hT⟩ := stateProbe_references p hp M K hK hsq e he ho hexp hρ ht hs
    (by linarith)
  let p₀ : Matrix I I ℂ × Matrix I I ℂ :=
    ((s ^ 2 * lam ^ 2) • 1, lam ^ 2 • 1)
  have h₀ : p₀ ∈ D := href
  have hcv : Convex ℝ D := (listCovariances_convex e _ _ s).prod (testCovariances_convex _)
  have hcp : IsCompact D := (listCovariances_compact e _ ho _ s).prod
    (stateProbe_compact e he ho hρ ht)
  have hpd (q : Matrix I I ℂ × Matrix I I ℂ) (hq : q ∈ D) :
      q.1.PosSemidef ∧ q.2.PosSemidef ∧ (∀ i j, (q.1 i j).im = 0) ∧
        (∀ i j, (q.2 i j).im = 0) ∧ (covarianceMarginal e q.1).PosSemidef ∧
        (X * X - covarianceMarginal e q.1).PosSemidef :=
    ⟨hq.1.1.1, hq.2.1.1, hq.1.1.2, hq.2.1.2, covarianceMarginal_psd e he hq.1.1, hq.1.2.1⟩
  obtain ⟨t, htr, htP, htT, hobj⟩ := covariance_choice_regularized e he hX ht hcp hcv hpd
    h₀ ⟨hP, hT⟩ hs (by linarith)
  have htD : t ∈ D := by
    obtain ⟨q, hq, rfl⟩ := htr
    exact hcv hq h₀ (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)])
      (sq_nonneg s) (sub_add_cancel _ _)
  let v : I → ℂ := fun a => (X * e a).trace
  let Y := vecMulVec v v
  have hY : Y ∈ sD :=
    blockCovarianceDefect_singleton_feasible e he hexp p M hX.isHermitian s hδ
  have hzero : (0 : Matrix I I ℂ) ∈ tD := by
    refine ⟨⟨Matrix.PosSemidef.zero, fun _ _ => rfl⟩, ?_⟩
    intro z
    rw [map_zero]
    norm_num
  have hYA := (hermitian_basis_singleton e he hexp hX.isHermitian).2
  exact ⟨t, htD, htP, htT,
    covariance_mass_of_singleton e he hX ht hY.1 htP htT htD.1.1.2 htD.1.2.1
      hYA hs hs1 (hobj (Y, 0) ⟨hY, hzero⟩), hobj⟩


omit [Fintype I] in
theorem state_mixed_trace_lower [DecidableEq N] {X A B : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1) (ha : (X * X - A).PosSemidef)
    (hb : (X * X - B).PosSemidef) :
    B.trace.re + A.trace.re - 1 ≤ (X⁻¹ * B * X⁻¹ * A).trace.re := by
  let K := X⁻¹
  have hk : K.IsHermitian := hX.posSemidef.inv.isHermitian
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hI : K * (X * X) * K = 1 := by
    rw [← Matrix.mul_assoc K X X, show K * X = 1 from Matrix.nonsing_inv_mul X hdet,
      Matrix.one_mul, show X * K = 1 from Matrix.mul_nonsing_inv X hdet]
  have hcyc : (K * B * K * (X * X)).trace = B.trace := by
    calc
      _ = ((K * B) * (K * (X * X))).trace := by rw [Matrix.mul_assoc (K * B)]
      _ = ((K * (X * X)) * K * B).trace := by
        rw [Matrix.trace_mul_comm (K * B), ← Matrix.mul_assoc]
      _ = _ := by rw [hI, Matrix.one_mul]
  have h := Comparison.re_trace_mul_nonneg (by
    simpa only [hk.eq] using hb.mul_mul_conjTranspose_same K) ha
  change 0 ≤ (K * (X * X - B) * K * (X * X - A)).trace.re at h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    hI, Matrix.one_mul, hcyc, ht] at h
  change B.trace.re + A.trace.re - 1 ≤ (K * B * K * A).trace.re
  linarith only [h]

/-- Numerical outer-score lower bound for the actual challenger (M12). -/
theorem challenger_score_lower [DecidableEq N] [DecidableEq I]
    (e : I → Matrix N N ℂ) {X : Matrix N N ℂ}
    (hX : X.PosDef) (ht : (X * X).trace.re = 1) (Y S P T : Matrix I I ℂ)
    (hP : (X * X - covarianceMarginal e P).PosSemidef)
    (hY : (X * X - covarianceMarginal e Y).PosSemidef)
    (hm : 1 - (1 / 100000 : ℝ) ≤ covMass e P)
    (hmY : covMass e P - 991 * (1 / 100000 : ℝ) ^ 2 ≤ covMass e Y)
    (hobj : -2 * (1 / 100000 : ℝ) ≤ covarianceObjective e X⁻¹
      (1 / 100000) (Y, S) (P, T)) :
    (49 / 100 : ℝ) <
      weightedScore (fun x : I × (I × (N × N)) =>
        pairProduct e X⁻¹ x.1 x.2.1 x.2.2.1 x.2.2.2) Y S P T := by
  have hg := state_mixed_trace_lower hX ht hP hY
  change covMass e Y + covMass e P - 1 ≤ covGram e X⁻¹ Y P at hg
  simp only [covarianceObjective] at hobj
  norm_num at hobj hm hmY ⊢
  linarith only [hg, hobj, hm, hmY]

end Papers.LowTotalDegree.RevisedTensor
