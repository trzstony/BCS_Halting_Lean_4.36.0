module

public import Papers.LowTotalDegree.RevisedTensor.ChallengerProduct
import Mathlib.Tactic

/-! The appended state block and the principal blocks of the rectangular modulus. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I]

/-- The rectangular row consists of the original columns and one regularizer. -/
def appendChallenger (W : I → Matrix N N ℂ) (X : Matrix N N ℂ) (s : ℝ) :
    I ⊕ Unit → Matrix N N ℂ :=
  Sum.elim W (fun _ => (s : ℂ) • X)

def challengerRow (B : I → Matrix N N ℂ) : Matrix (Unit × N) (I × N) ℂ :=
  of fun p q => B q.1 p.2 q.2

def singletonLift (R : Matrix N N ℂ) : Matrix (Unit × N) (Unit × N) ℂ :=
  R.submatrix Prod.snd Prod.snd

theorem singletonLift_mul (R T : Matrix N N ℂ) :
    singletonLift (R * T) = singletonLift R * singletonLift T := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [singletonLift, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]

omit [Fintype N] in
theorem singletonLift_psd {R : Matrix N N ℂ} (hR : R.PosSemidef) :
    (singletonLift R).PosSemidef := hR.submatrix _

omit [Fintype N] in
theorem singletonLift_one [DecidableEq N] :
    singletonLift (1 : Matrix N N ℂ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a
  cases b
  simp [singletonLift, Matrix.one_apply]

theorem challengerRow_gram (B : I → Matrix N N ℂ) :
    challengerRow B * (challengerRow B)ᴴ = singletonLift (∑ j, B j * (B j)ᴴ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [challengerRow, singletonLift, Matrix.of_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype I] in
theorem challengerRow_block (B : I → Matrix N N ℂ) (R : Matrix N N ℂ) (i j : I) :
    ((challengerRow B)ᴴ * singletonLift R * challengerRow B).submatrix
      (fun n => (i, n)) (fun n => (j, n)) = (B i)ᴴ * R * B j := by
  ext m n
  simp only [challengerRow, singletonLift, Matrix.of_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_unique]

open scoped Classical in
theorem challengerRow_modulus (B : I → Matrix N N ℂ) (R H : Matrix N N ℂ)
    (hR : R.PosSemidef) (hH : ∑ j, B j * (B j)ᴴ = H) (hRH : R * H * R = 1) :
    CFC.sqrt ((challengerRow B)ᴴ * challengerRow B) =
      (challengerRow B)ᴴ * singletonLift R * challengerRow B := by
  let G := challengerRow B
  let T := singletonLift R
  have hg : G * Gᴴ = singletonLift H := (challengerRow_gram B).trans (congrArg singletonLift hH)
  have hT : T * singletonLift H * T = 1 := by
    rw [← singletonLift_mul, ← singletonLift_mul, hRH, singletonLift_one]
  refine CFC.sqrt_unique ?_ ((singletonLift_psd hR).conjTranspose_mul_mul_same G).nonneg
  calc
    (Gᴴ * T * G) * (Gᴴ * T * G) =
        Gᴴ * (T * (G * Gᴴ) * T) * G := by simp only [Matrix.mul_assoc]
    _ = Gᴴ * G := by rw [hg, hT, Matrix.mul_one]

theorem appendChallenger_gram (W : I → Matrix N N ℂ) (X : Matrix N N ℂ) (s : ℝ)
    (hW : ∀ i, (W i).IsHermitian) (hX : X.IsHermitian) :
    (∑ j, appendChallenger W X s j * (appendChallenger W X s j)ᴴ) =
      (∑ i, W i * W i) + ((s ^ 2 : ℝ) : ℂ) • (X * X) := by
  simp only [Fintype.sum_sum_type, appendChallenger, Sum.elim_inl, Sum.elim_inr,
    (hW _).eq, check_smul_adjoint, hX.eq, Fintype.sum_unique, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Complex.ofReal_mul, pow_two]


set_option maxHeartbeats 600000 in
-- Unfold the rectangular row only at its individual principal blocks.
open scoped Classical in
theorem challengerPair_defect
    {Q A : Type*} [Fintype Q] [Fintype A] (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (M K : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (K x a).IsHermitian) (hKsq : ∀ x a, K x a * K x a = M x a)
    (hM : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) {s : ℝ} (hs : 0 < s) :
    let R := challengerRoot (∑ i, W i * W i) (X * X) s
    (∑ i, ∑ j, blockDefect p M (challengerPair W R i j)) ≤
      2 * ((∑ i, blockDefect p M (W i)) + s ^ 2 * blockDefect p M X) := by
  classical
  let D := appendChallenger W X s
  let G := challengerRow D
  let B := ∑ i, W i * W i
  let H := B + ((s ^ 2 : ℝ) : ℂ) • (X * X)
  let R := challengerRoot B (X * X) s
  have hB : B.PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => by
      simpa only [(hW i).eq] using Matrix.posSemidef_conjTranspose_mul_self (W i)
  have hXX : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hH : H.PosDef := challenger_regularizer_pd B (X * X) hB hXX hs
  have he : CFC.sqrt (Gᴴ * G) = Gᴴ * singletonLift R * G :=
    challengerRow_modulus D R H (challengerRoot_psd B (X * X) s)
      (appendChallenger_gram W X s hW hX.isHermitian) (inverse_root_sandwich hH)
  have hsub (i j : I) : (CFC.sqrt (Gᴴ * G)).submatrix
      (fun n => ((Sum.inl i : I ⊕ Unit), n)) (fun n => (Sum.inl j, n)) =
        challengerPair W R i j := by
    rw [he, challengerRow_block D R]
    simp only [D, appendChallenger, Sum.elim_inl, challengerPair, (hW _).eq]
  have hu := block_modulus_defect p hp hp1 M K hK hKsq hM G
  have hG (j : I ⊕ Unit) :
      G.submatrix (fun n => ((), n)) (fun n => (j, n)) = D j := rfl
  have hn (i j : I ⊕ Unit) := blockDefect_nonneg p hp1 hp M K hK hKsq hM
    ((CFC.sqrt (Gᴴ * G)).submatrix (fun n => (i, n)) (fun n => (j, n)))
  have hrhs : (∑ j, blockDefect p M (D j)) =
      (∑ j, blockDefect p M (W j)) + s ^ 2 * blockDefect p M X := by
    simp only [D, appendChallenger, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique]
    rw [← check_smul_defect p M (s ^ 2) (sq_nonneg s), Real.sqrt_sq hs.le]
  change (∑ i, ∑ j, blockDefect p M (challengerPair W R i j)) ≤ _
  calc
    _ ≤ ∑ i : I ⊕ Unit, ∑ j : I ⊕ Unit,
        blockDefect p M ((CFC.sqrt (Gᴴ * G)).submatrix (fun n => (i, n)) (fun n => (j, n))) := by
      simp only [Fintype.sum_sum_type, hsub]
      refine le_trans (sum_le_sum fun i _ => le_add_of_nonneg_right
        (sum_nonneg (s := (univ : Finset Unit)) fun j _ => hn (.inl i) (.inr j))) ?_
      exact le_add_of_nonneg_right (sum_nonneg (s := (univ : Finset Unit)) fun i _ =>
        add_nonneg (sum_nonneg (s := (univ : Finset I)) fun j _ => hn (.inr i) (.inl j))
          (sum_nonneg (s := (univ : Finset Unit)) fun j _ => hn (.inr i) (.inr j)))
    _ ≤ _ := by
      simpa only [Fintype.sum_unique, hG, hrhs] using hu


set_option maxHeartbeats 650000 in
-- Transfer the three initial bounds to the actual pair-indexed list.
open scoped Classical in
theorem checkedChallenger_ninety {Q A S G : Type*}
    [Fintype Q] [Fintype A] [Fintype S] [Fintype G]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hc : (X * X - ∑ i, W i * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ (1 / 100000 : ℝ) ^ 2) :
    let A₀ := ∑ i, W i * W i
    let R := challengerRoot A₀ (X * X) (1 / 100000)
    let U := checkedListPower law.point
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
      (fun j : I × I => challengerPair W R j.1 j.2) 90
    (∑ j, blockDefect law.point M (U j)) < (1 / 100000 : ℝ) ^ 2 ∧
      A₀.trace.re - 991 * (1 / 100000 : ℝ) ^ 2 ≤ ∑ j, rectSquare (U j) := by
  classical
  let K x a := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hbd := challengerPair_bounds W hW hX ht hc (s := 1 / 100000) (by norm_num)
  have hh := challengerPair_defect law.point law.point_nonneg law.point_total M K
    hK hsq (fun x => (hM x).2) W hW hX (s := 1 / 100000) (by norm_num)
  refine checkedListPower_ninety law f B hB hcoll M hM havg _ hX ht
    ?_ ?_ hδ ?_ _ ?_
  · simpa only [Fintype.sum_prod_type] using hbd.1
  · simpa only [Fintype.sum_prod_type] using hbd.2.1
  · simp only [Fintype.sum_prod_type]
    refine hh.trans ?_
    have hδ' := mul_le_mul_of_nonneg_left hδ (sq_nonneg (1 / 100000 : ℝ))
    linarith only [hd, hδ']
  · simpa only [Fintype.sum_prod_type] using hbd.2.2

end Papers.LowTotalDegree.RevisedTensor
