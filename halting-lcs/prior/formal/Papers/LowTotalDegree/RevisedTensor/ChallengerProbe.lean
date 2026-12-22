module

public import Papers.LowTotalDegree.RevisedTensor.ChallengerRow
import Mathlib.Tactic

/-! A mixed-input product list consumes one matrix-coefficient budget. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I J : Type*} [Fintype N] [Fintype I] [Fintype J]

theorem realForm_matrix_smul (A : Matrix N N ℂ) (c : ℝ) (v : N → ℂ) :
    realForm ((c : ℂ) • A) v v = c * realForm A v v := by
  simp only [realForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [Fintype I] in
/-- The exact quadratic-form cap for one group of product coefficients. -/
theorem challengerProbe_sum_cap [DecidableEq N]
    (W : J → Matrix N N ℂ) {ρ R : Matrix N N ℂ} (hR : R.IsHermitian)
    (hW : ∀ i, (W i).IsHermitian) (hcap : (ρ - ∑ j, W j * W j).PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (hρc : ((c : ℂ) • (1 : Matrix N N ℂ) - R * ρ * R).PosSemidef) (w : N → ℂ) :
    (∑ j, realForm ρ ((R * W j) *ᵥ w) ((R * W j) *ᵥ w)) ≤ c * realForm ρ w w := by
  have h (j : J) :
      realForm ρ ((R * W j) *ᵥ w) ((R * W j) *ᵥ w) =
        realForm (W j * (R * ρ * R) * W j) w w := by
    have he := quadraticForm_sandwich (W j * R) ρ w
    simp only [Matrix.conjTranspose_mul, hR.eq, (hW j).eq, Matrix.mul_assoc] at he ⊢
    exact he.symm
  have hi (j : J) :
      (((c : ℂ) • (W j * W j)) - W j * (R * ρ * R) * W j).PosSemidef := by
    have hh := hρc.mul_mul_conjTranspose_same (W j)
    simpa only [(hW j).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one] using hh
  calc
    _ ≤ ∑ j, c * realForm (W j * W j) w w :=
      sum_le_sum fun j _ => by rw [h, ← realForm_matrix_smul]; exact realForm_cap (hi j) w
    _ = c * realForm (∑ j, W j * W j) w w := by rw [← Finset.mul_sum, realForm_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (realForm_cap hcap w) hc

/-- A rank-one probe budget on the first family yields a probe budget on
all products, without multiplying any matrix norm. -/
theorem challenger_mixed_probe [DecidableEq N] (B : I → Matrix N N ℂ)
    (W : J → Matrix N N ℂ) {ρ R : Matrix N N ℂ} (hR : R.IsHermitian)
    (hW : ∀ i, (W i).IsHermitian) (hcap : (ρ - ∑ j, W j * W j).PosSemidef)
    (hρ : ρ.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hρc : ((c : ℂ) • (1 : Matrix N N ℂ) - R * ρ * R).PosSemidef)
    (hB : ListProbeBound ρ B 1) :
    ListProbeBound ρ (fun z : I × J => B z.1 * R * W z.2) c := by
  intro v w
  simp only [Fintype.sum_prod_type, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, realForm ρ v v * realForm ρ ((R * W j) *ᵥ w) ((R * W j) *ᵥ w) :=
      sum_le_sum fun j _ => by
        have h := hB v ((R * W j) *ᵥ w)
        simpa only [one_mul, ← Matrix.mulVec_mulVec] using h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (challengerProbe_sum_cap W hR hW hcap hc hρc w)
        (realForm_psd_nonneg hρ v)
      simpa only [mul_left_comm c (realForm ρ v v), mul_assoc] using h


omit [Fintype I] [Fintype J] in
theorem probe_adjoint (B : Matrix N N ℂ) (v w : N → ℂ) :
    Complex.normSq (star v ⬝ᵥ (Bᴴ *ᵥ w)) = Complex.normSq (star w ⬝ᵥ (B *ᵥ v)) := by
  have he : star v ⬝ᵥ (Bᴴ *ᵥ w) = star (star w ⬝ᵥ (B *ᵥ v)) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rw [he, Complex.star_def, Complex.normSq_conj]

omit [Fintype J] in
theorem listProbe_adjoint {ρ : Matrix N N ℂ} {B : I → Matrix N N ℂ} {c : ℝ}
    (h : ListProbeBound ρ B c) : ListProbeBound ρ (fun i => (B i)ᴴ) c := by
  intro v w
  simp only [probe_adjoint]
  simpa only [mul_left_comm c, mul_assoc, mul_comm (realForm ρ w w)] using h w v

theorem listProbe_union {ρ : Matrix N N ℂ} {U : I → Matrix N N ℂ}
    {V : J → Matrix N N ℂ} {a b : ℝ} (hU : ListProbeBound ρ U a) (hV : ListProbeBound ρ V b) :
    ListProbeBound ρ (Sum.elim U V) (a + b) := by
  intro v w
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_mul]
  exact add_le_add (hU v w) (hV v w)

/-- A fixed history acts linearly on the original list entry. -/
noncomputable def checkAlong {Q A : Type*} (p : Q → ℝ)
    (L : Q → A → Matrix N N ℂ) : (n : ℕ) → CheckPath Q A Unit n →
    Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ
  | 0 => fun _ => LinearMap.id
  | n + 1 => fun j =>
    { toFun := fun W => (√(p j.1) : ℂ) •
          (L j.1 j.2.1 * checkAlong p L n j.2.2 W * (L j.1 j.2.1)ᴴ)
      map_add' := fun X Y => by simp only [map_add, Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := fun c X => by simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul,
        RingHom.id_apply, smul_comm (√(p j.1) : ℂ) c] }

/-- Retain only the sampled outcomes, independently of the original index. -/
def checkPathHistory {Q A : Type*} : (n : ℕ) → CheckPath Q A I n → CheckPath Q A Unit n
  | 0 => fun _ => ⟨()⟩
  | n + 1 => fun j => (j.1, j.2.1, checkPathHistory n j.2.2)

/-- The original index at the bottom of a history. -/
def checkPathInput {Q A : Type*} : (n : ℕ) → CheckPath Q A I n → I
  | 0 => fun j => j.down
  | n + 1 => fun j => checkPathInput n j.2.2

omit [Fintype I] [Fintype J] in
theorem checkedListPower_history {Q A : Type*} (p : Q → ℝ)
    (L : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ) (n : ℕ) (j : CheckPath Q A I n) :
    checkedListPower p L W n j =
      checkAlong p L n (checkPathHistory n j) (W (checkPathInput n j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (√(p j.1) : ℂ) •
      (L j.1 j.2.1 * checkedListPower p L W n j.2.2 * (L j.1 j.2.1)ᴴ) = _
    rw [ih]
    rfl

omit [Fintype J] in
/-- In particular, mixing input columns commutes with all the checks along
a fixed history, with no assumption on the mixing coefficients. -/
theorem checkAlong_mix {Q A : Type*} (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (c : I → ℂ) (n : ℕ) (h : CheckPath Q A Unit n) :
    checkAlong p L n h (∑ i, c i • W i) = ∑ i, c i • checkAlong p L n h (W i) := by
  simp only [map_sum, map_smul]


/-- Attach an arbitrary original index to the specified check history. -/
def checkPathAt {Q A : Type*} : (n : ℕ) → CheckPath Q A Unit n → I → CheckPath Q A I n
  | 0 => fun _ i => ⟨i⟩
  | n + 1 => fun h i => (h.1, h.2.1, checkPathAt n h.2.2 i)

omit [Fintype I] in
theorem checkPathAt_history {Q A : Type*} (n : ℕ) (h : CheckPath Q A Unit n) (i : I) :
    checkPathHistory n (checkPathAt n h i) = h := by
  induction n with
  | zero => rcases h with ⟨⟨⟩⟩; rfl
  | succ n ih =>
    change (h.1, h.2.1, checkPathHistory n (checkPathAt n h.2.2 i)) = h
    rw [ih]
    rfl

omit [Fintype I] in
theorem checkPathAt_input {Q A : Type*} (n : ℕ) (h : CheckPath Q A Unit n) (i : I) :
    checkPathInput n (checkPathAt n h i) = i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih h.2.2

omit [Fintype I] in
theorem checkPathAt_reassemble {Q A : Type*} (n : ℕ) (j : CheckPath Q A I n) :
    checkPathAt n (checkPathHistory n j) (checkPathInput n j) = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (j.1, j.2.1, checkPathAt n (checkPathHistory n j.2.2)
      (checkPathInput n j.2.2)) = j
    rw [ih]
    rfl

/-- Separate the original label from the full history without changing multiplicities. -/
def checkPathEquiv {Q A : Type*} (n : ℕ) :
    CheckPath Q A I n ≃ CheckPath Q A Unit n × I :=
  { toFun := fun j => (checkPathHistory n j, checkPathInput n j)
    invFun := fun j => checkPathAt n j.1 j.2
    left_inv := checkPathAt_reassemble n
    right_inv := fun j => Prod.ext (checkPathAt_history n j.1 j.2) (checkPathAt_input n j.1 j.2) }

omit [Fintype J] in
theorem checkedListPower_mix {Q A : Type*} (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (c : I → ℂ) (n : ℕ) (h : CheckPath Q A Unit n) :
    checkAlong p L n h (∑ i, c i • W i) =
      ∑ i, c i • checkedListPower p L W n (checkPathAt n h i) := by
  simp only [checkedListPower_history, checkPathAt_history, checkPathAt_input, checkAlong_mix]


omit [Fintype I] in
theorem challenger_mixed_root_probe [DecidableEq N] {B : J → Matrix N N ℂ}
    (W : J → Matrix N N ℂ) {ρ : Matrix N N ℂ} (hρ : ρ.PosDef)
    (hW : ∀ j, (W j).IsHermitian) (hcap : (ρ - ∑ j, W j * W j).PosSemidef)
    {s : ℝ} (hs : 0 < s) (hB : ListProbeBound ρ B 1) :
    let R := challengerRoot (∑ j, W j * W j) ρ s
    ListProbeBound ρ (fun z : J × J => B z.1 * R * W z.2) (s ^ 2)⁻¹ := by
  let A := ∑ j, W j * W j
  let R := challengerRoot A ρ s
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun j _ => by
    simpa only [(hW j).eq] using Matrix.posSemidef_conjTranspose_mul_self (W j)
  have hh := challengerRoot_state_cap A ρ hA hρ hs
  have hc : 0 ≤ (s ^ 2)⁻¹ := by positivity
  have hR := (challengerRoot_psd A ρ s).isHermitian
  have he : ((s ^ 2)⁻¹ : ℝ) • (1 : Matrix N N ℂ) =
      (((s ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix N N ℂ) := by
    ext i j
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  change (((s ^ 2)⁻¹ : ℝ) • (1 : Matrix N N ℂ) - R * ρ * R).PosSemidef at hh
  rw [he] at hh
  exact challenger_mixed_probe B W hR hW hcap hρ.posSemidef hc hh hB

theorem challenger_checked_probe_constant :
    2 * ((3 / 4 : ℝ) ^ 90 * ((1 / 100000 : ℝ) ^ 2)⁻¹) < 1 := by norm_num

end Papers.LowTotalDegree.RevisedTensor
