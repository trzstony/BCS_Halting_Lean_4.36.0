module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Pairwise-independent sampling on bilinear surfaces

Distinct rows (and distinct columns) of the Friedl–Sudan bilinear grid give independent
uniform affine line descriptors. Directions are unrestricted: zero directions are retained,
so no conditioning or approximation is needed in the independence identities.
-/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanSampling

open Finset

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Evaluation of a random affine map at two distinct parameters is a bijection. -/
def evalPairEquiv (a b : F) (hab : a ≠ b) : (V × V) ≃ (V × V) where
  toFun p := (p.1 + a • p.2, p.1 + b • p.2)
  invFun p :=
    let v := (b - a)⁻¹ • (p.2 - p.1)
    (p.1 - a • v, v)
  left_inv p := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have h : p.1 + b • p.2 - (p.1 + a • p.2) = (b - a) • p.2 := by
      rw [sub_smul]
      abel
    simp only [h, inv_smul_smul₀ hba, add_sub_cancel_right]
  right_inv p := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    let v := (b - a)⁻¹ • (p.2 - p.1)
    have h : b • v - a • v = p.2 - p.1 := by
      rw [← sub_smul]
      exact smul_inv_smul₀ hba _
    change (p.1 - a • v + a • v, p.1 - a • v + b • v) = p
    refine Prod.ext (sub_add_cancel _ _) ?_
    rw [show p.1 - a • v + b • v = p.1 + (b • v - a • v) by abel, h]
    abel_nf

/-- The normalized counting average of a real-valued table. -/
noncomputable def avg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card B : ℝ)]

theorem avg_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    avg (fun p : A × B => f p.1 * g p.2) = avg f * avg g := by
  rw [avg_prod]
  simp only [avg, ← Finset.mul_sum, ← Finset.sum_mul, mul_div_assoc]
  simp only [div_eq_mul_inv]
  ring

/-- A row descriptor for the grid with coordinates grouped as `((x,h₂),(h₁,h₃))`. -/
def row (a : F) (p : (V × V) × (V × V)) : V × V := p.1 + a • p.2

/-- Exchange the two directions to view the same grid by columns. -/
def swapDirections : ((V × V) × (V × V)) ≃ ((V × V) × (V × V)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _p := rfl
  right_inv _p := rfl

/-- A column descriptor for the same grid. -/
def col (b : F) (p : (V × V) × (V × V)) : V × V := row b (swapDirections p)

theorem row_col_eval_eq (a b : F) (p : (V × V) × (V × V)) :
    (row a p).1 + b • (row a p).2 = (col b p).1 + a • (col b p).2 := by
  change p.1.1 + a • p.2.1 + b • (p.1.2 + a • p.2.2) =
    p.1.1 + b • p.1.2 + a • (p.2.1 + b • p.2.2)
  simp only [smul_add, smul_smul]
  rw [mul_comm b a]
  abel

variable [Fintype V]

/-- Exact joint uniformity of two distinct row descriptors. -/
theorem avg_pair_row {a b : F} (hab : a ≠ b) (g : (V × V) × (V × V) → ℝ) :
    avg (fun p => g (row a p, row b p)) = avg g :=
  avg_equiv (evalPairEquiv a b hab) g

/-- Exact joint uniformity of two distinct column descriptors. -/
theorem avg_pair_col {a b : F} (hab : a ≠ b) (g : (V × V) × (V × V) → ℝ) :
    avg (fun p => g (col a p, col b p)) = avg g := by
  rw [← avg_pair_row hab g]
  exact avg_equiv (swapDirections (V := V)) (fun p => g (row a p, row b p))

/-- The marginal of a single row is exactly uniform. -/
theorem avg_row (a : F) (g : V × V → ℝ) : avg (fun p => g (row a p)) = avg g := by
  let e : ((V × V) × (V × V)) ≃ ((V × V) × (V × V)) :=
    ⟨fun p => (row a p, p.2), fun p => (p.1 - a • p.2, p.2),
      fun p => Prod.ext (add_sub_cancel_right _ _) rfl,
      fun p => Prod.ext (sub_add_cancel _ _) rfl⟩
  calc
    _ = avg (fun p : (V × V) × (V × V) => g p.1) := avg_equiv e _
    _ = _ := by
      rw [avg_prod]
      have hz : (Fintype.card (V × V) : ℝ) ≠ 0 := by positivity
      simp only [avg, Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm _ (g _),
        mul_div_cancel_right₀ _ hz]

/-- The marginal of a single column is exactly uniform. -/
theorem avg_col (a : F) (g : V × V → ℝ) : avg (fun p => g (col a p)) = avg g :=
  (avg_equiv (swapDirections (V := V)) (fun p => g (row a p))).trans (avg_row a g)

section Concentration

theorem avg_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have hz : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp only [avg, Finset.sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hz]

theorem avg_cmul {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_div {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    avg (fun a => f a / c) = avg f / c := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [mul_comm c]

private theorem avg_comm_sum {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg, ← Finset.sum_div]
  exact congrArg (· / (Fintype.card A : ℝ)) Finset.sum_comm

private theorem variance_le_mean {A : Type*} [Fintype A] [Nonempty A] (g : A → ℝ)
    (h₀ : ∀ a, 0 ≤ g a) (h₁ : ∀ a, g a ≤ 1) :
    avg (fun a => (g a - avg g) ^ 2) ≤ avg g := by
  calc
    _ ≤ avg (fun a => (1 - 2 * avg g) * g a + (avg g) ^ 2) := by
      refine avg_mono fun a => ?_
      nlinarith [mul_nonneg (h₀ a) (sub_nonneg.mpr (h₁ a))]
    _ = avg g - (avg g) ^ 2 := by
      rw [avg_add, avg_cmul, avg_const]
      ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

variable [Fintype F]

private theorem row_variance (g : V × V → ℝ) (h₀ : ∀ w, 0 ≤ g w) (h₁ : ∀ w, g w ≤ 1) :
    avg (fun p => (avg (fun a : F => g (row a p)) - avg g) ^ 2) ≤
      avg g / Fintype.card F := by
  classical
  let μ := avg g
  let z (a : F) (p : (V × V) × (V × V)) := g (row a p) - μ
  let v := avg (fun w => (g w - μ) ^ 2)
  have hpair (a b : F) :
      avg (fun p => z a p * z b p) = if a = b then v else 0 := by
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl]
      simpa only [z, v, pow_two] using avg_row a (fun w => (g w - μ) * (g w - μ))
    · rw [ite_eq_right hab]
      change avg (fun p => (g (row a p) - μ) * (g (row b p) - μ)) = 0
      rw [avg_pair_row hab (fun q => (g q.1 - μ) * (g q.2 - μ)),
        avg_prod_mul (fun q : V × V => g q - μ) (fun q : V × V => g q - μ)]
      simp only [avg_sub, avg_const, μ, sub_self, zero_mul]
  have hz : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hv (p : (V × V) × (V × V)) :
      (avg (fun a : F => g (row a p)) - μ) ^ 2 =
        (∑ a, ∑ b, z a p * z b p) / (Fintype.card F : ℝ) ^ 2 := by
    have he : avg (fun a : F => g (row a p)) - μ = avg (fun a => z a p) := by
      rw [show (fun a => z a p) = (fun a : F => g (row a p) - μ) from rfl, avg_sub, avg_const]
    rw [he, avg, div_pow, pow_two (∑ a, z a p), Fintype.sum_mul_sum]
  change avg (fun p => (avg (fun a : F => g (row a p)) - μ) ^ 2) ≤ μ / Fintype.card F
  simp_rw [hv]
  rw [avg_div, avg_comm_sum]
  simp_rw [avg_comm_sum, hpair, sum_ite_eq, mem_univ, ite_true]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, pow_two, ← div_div]
  rw [mul_comm, mul_div_cancel_right₀ _ hz]
  exact div_le_div_of_nonneg_right (variance_le_mean g h₀ h₁) (by positivity)

open scoped Classical in
/-- An upper-tail bound for row averages, linear in the global mean line error. -/
theorem upperTail_row (g : V × V → ℝ) (h₀ : ∀ w, 0 ≤ g w) (h₁ : ∀ w, g w ≤ 1)
    {τ : ℝ} (hτ : avg g < τ) :
    avg (fun p => if τ ≤ avg (fun a : F => g (row a p)) then 1 else 0) ≤
      avg g / (Fintype.card F * (τ - avg g) ^ 2) := by
  have hd : 0 < τ - avg g := sub_pos.mpr hτ
  calc
    _ ≤ avg (fun p => (avg (fun a : F => g (row a p)) - avg g) ^ 2 / (τ - avg g) ^ 2) := by
      refine avg_mono fun p => ?_
      by_cases hp : τ ≤ avg (fun a : F => g (row a p))
      · rw [ite_eq_left hp, le_div_iff₀ (sq_pos_of_pos hd), one_mul]
        exact pow_le_pow_left₀ hd.le (sub_le_sub_right hp _) _
      · rw [ite_eq_right hp]
        positivity
    _ ≤ _ := by
      rw [avg_div, ← div_div]
      exact div_le_div_of_nonneg_right (row_variance g h₀ h₁) (sq_nonneg _)

open scoped Classical in
/-- The same upper-tail bound holds for column averages. -/
theorem upperTail_col (g : V × V → ℝ) (h₀ : ∀ w, 0 ≤ g w) (h₁ : ∀ w, g w ≤ 1)
    {τ : ℝ} (hτ : avg g < τ) :
    avg (fun p => if τ ≤ avg (fun a : F => g (col a p)) then 1 else 0) ≤
      avg g / (Fintype.card F * (τ - avg g) ^ 2) := by
  exact (avg_equiv (swapDirections (V := V))
    (fun p => if τ ≤ avg (fun a : F => g (row a p)) then 1 else 0)).le.trans
      (upperTail_row g h₀ h₁ hτ)

open scoped Classical in
/-- The four row/column tests in the bilinear Friedl–Sudan proof jointly fail with
probability at most half the global error, for an absolute field-size threshold. -/
theorem fourTests_disagreement_le (g h : V × V → ℝ)
    (hg₀ : ∀ w, 0 ≤ g w) (hg₁ : ∀ w, g w ≤ 1)
    (hh₀ : ∀ w, 0 ≤ h w) (hh₁ : ∀ w, h w ≤ 1)
    (heq : avg h = avg g) (hsmall : avg g ≤ 1 / 100) (hcard : 3200 ≤ Fintype.card F)
    (bad : ((V × V) × (V × V)) → Prop)
    (hgood : ∀ p, avg (fun a : F => g (row a p)) < 1 / 16 →
      avg (fun a : F => g (col a p)) < 1 / 16 →
      avg (fun a : F => h (row a p)) < 1 / 16 →
      avg (fun a : F => h (col a p)) < 1 / 16 → ¬bad p) :
    avg (fun p => if bad p then 1 else 0) ≤ avg g / 2 := by
  let er (f : V × V → ℝ) (p : (V × V) × (V × V)) : ℝ :=
    if 1 / 16 ≤ avg (fun a : F => f (row a p)) then 1 else 0
  let ec (f : V × V → ℝ) (p : (V × V) × (V × V)) : ℝ :=
    if 1 / 16 ≤ avg (fun a : F => f (col a p)) then 1 else 0
  have hτ : avg g < 1 / 16 := lt_of_le_of_lt hsmall (by norm_num)
  have hτ' : avg h < 1 / 16 := heq ▸ hτ
  have hbound : avg g / (Fintype.card F * (1 / 16 - avg g) ^ 2) ≤ avg g / 8 := by
    have hz : 0 ≤ avg g := div_nonneg (sum_nonneg fun w _ => hg₀ w) (by positivity)
    have hq : (3200 : ℝ) ≤ Fintype.card F := by exact_mod_cast hcard
    have hsq : (1 / 20 : ℝ) ^ 2 ≤ (1 / 16 - avg g) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hden : (8 : ℝ) ≤ Fintype.card F * (1 / 16 - avg g) ^ 2 := by
      calc
        _ = (3200 : ℝ) * (1 / 20) ^ 2 := by norm_num
        _ ≤ _ := mul_le_mul hq hsq (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left hz (by norm_num) hden
  have hrg : avg (er g) ≤ avg g / 8 := (upperTail_row g hg₀ hg₁ hτ).trans hbound
  have hcg : avg (ec g) ≤ avg g / 8 := (upperTail_col g hg₀ hg₁ hτ).trans hbound
  have hrh : avg (er h) ≤ avg g / 8 := by
    refine (upperTail_row h hh₀ hh₁ hτ').trans ?_
    rwa [heq]
  have hch : avg (ec h) ≤ avg g / 8 := by
    refine (upperTail_col h hh₀ hh₁ hτ').trans ?_
    rwa [heq]
  calc
    _ ≤ avg (fun p => er g p + ec g p + er h p + ec h p) := by
      refine avg_mono fun p => ?_
      unfold er ec
      by_cases hb : bad p
      · rw [ite_eq_left hb]
        split_ifs <;> norm_num
        exact False.elim (hgood p (lt_of_not_ge ‹_›) (lt_of_not_ge ‹_›)
          (lt_of_not_ge ‹_›) (lt_of_not_ge ‹_›) hb)
      · rw [ite_eq_right hb]
        split_ifs <;> norm_num
    _ = avg (er g) + avg (ec g) + avg (er h) + avg (ec h) := by
      simp only [avg_add]
    _ ≤ _ := by linarith

/-- Shifting the basepoint along a line descriptor preserves its uniform law. -/
def shiftBase (a : F) : (V × V) ≃ (V × V) where
  toFun p := (p.1 + a • p.2, p.2)
  invFun p := (p.1 - a • p.2, p.2)
  left_inv _p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _p := Prod.ext (sub_add_cancel _ _) rfl

/-- Averaging any per-point statistic along the descriptor first does not change
its global average; no invariance premise on the statistic itself is needed. -/
theorem avg_shiftBase (g : V × V → ℝ) :
    avg (fun p => avg (fun a : F => g (shiftBase a p))) = avg g := by
  rw [← avg_prod (fun p : (V × V) × F => g (shiftBase p.2 p.1))]
  calc
    _ = avg (fun t : F × (V × V) => g (shiftBase t.1 t.2)) :=
      avg_equiv (Equiv.prodComm (V × V) F) _
    _ = _ := by
      rw [avg_prod (fun t : F × (V × V) => g (shiftBase t.1 t.2))]
      simp_rw [fun a : F => avg_equiv (shiftBase a) g]
      exact avg_const _

/-- The origin and two axis directions of the grid are independent and uniform.
The fourth coefficient is absent from the statistic and can be averaged out. -/
theorem avg_axes (g : V → V → V → ℝ) :
    avg (fun p : (V × V) × (V × V) => g p.1.1 p.2.1 p.1.2) =
      avg (fun x : V => avg (fun u : V => avg (fun v : V => g x u v))) := by
  calc
    _ = avg (fun p : (V × V) × (V × V) => g p.1.1 p.1.2 p.2.1) :=
      avg_equiv (swapDirections (V := V)) _
    _ = avg (fun p : V × V => avg (fun v : V => g p.1 p.2 v)) := by
      rw [avg_prod (fun p : (V × V) × (V × V) => g p.1.1 p.1.2 p.2.1)]
      congr 1
      funext p
      rw [avg_prod (fun q : V × V => g p.1 p.2 q.1)]
      simp_rw [avg_const]
    _ = _ := avg_prod (fun p : V × V => avg (fun v : V => g p.1 p.2 v))

end Concentration

section Plurality

variable {X L A : Type*} [Fintype X] [Fintype L] [Nonempty L]

open scoped Classical in
/-- Choosing the best fixed answer beats predicting one independent random sample by another. -/
theorem avg_plurality_le_disagreement (P : X → L → A) (c : X → A)
    (hc : ∀ x a, avg (fun v => if P x v ≠ c x then 1 else 0) ≤
      avg (fun v => if P x v ≠ a then 1 else 0)) :
    avg (fun x => avg (fun v => if P x v ≠ c x then 1 else 0)) ≤
      avg (fun x => avg (fun u => avg (fun v => if P x u ≠ P x v then 1 else 0))) := by
  refine avg_mono fun x => ?_
  calc
    _ = avg (fun _ : L => avg (fun v => if P x v ≠ c x then 1 else 0)) :=
      (avg_const _).symm
    _ ≤ _ := avg_mono fun u => by simpa only [ne_comm] using hc x (P x u)

open scoped Classical in
/-- The pointwise minimum rule moves the original point table by at most twice its loss. -/
theorem avg_plurality_moves (P : X → L → A) (f c : X → A)
    (hc : ∀ x a, avg (fun v => if P x v ≠ c x then 1 else 0) ≤
      avg (fun v => if P x v ≠ a then 1 else 0)) :
    avg (fun x => if f x ≠ c x then 1 else 0) ≤
      2 * avg (fun x => avg (fun v => if P x v ≠ f x then 1 else 0)) := by
  rw [← avg_cmul]
  refine avg_mono fun x => ?_
  have ht (v : L) : (if f x ≠ c x then (1 : ℝ) else 0) ≤
      (if P x v ≠ f x then 1 else 0) + (if P x v ≠ c x then 1 else 0) := by
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ h₃ <;> simp_all
  calc
    _ = avg (fun _ : L => if f x ≠ c x then (1 : ℝ) else 0) := (avg_const _).symm
    _ ≤ _ := (avg_mono ht).trans (by rw [avg_add]; linarith [hc x (f x)])

omit [Fintype X] [Nonempty L] in
open scoped Classical in
/-- A finite alphabet has an exact pointwise least-error choice. -/
theorem exists_avg_plurality [Finite A] [Nonempty A] (P : X → L → A) :
    ∃ c : X → A, ∀ x a, avg (fun v => if P x v ≠ c x then 1 else 0) ≤
      avg (fun v => if P x v ≠ a then 1 else 0) := by
  let _ := Fintype.ofFinite A
  have he (x : X) : ∃ a : A, ∀ b : A, avg (fun v => if P x v ≠ a then 1 else 0) ≤
      avg (fun v => if P x v ≠ b then 1 else 0) := by
    obtain ⟨a, -, ha⟩ := exists_min_image (univ : Finset A)
      (fun b => avg (fun v => if P x v ≠ b then 1 else 0)) univ_nonempty
    exact ⟨a, fun b => ha b (mem_univ b)⟩
  choose c hc using he
  exact ⟨c, hc⟩

end Plurality

end Papers.LowTotalDegree.FriedlSudanSampling
