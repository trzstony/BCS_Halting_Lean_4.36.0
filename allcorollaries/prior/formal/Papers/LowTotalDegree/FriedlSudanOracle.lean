module

public import Papers.LowTotalDegree.FriedlSudanReduction
public import Papers.LowTotalDegree.FriedlSudanSampling
import Mathlib.Tactic

/-!
# Descriptor form of the exact line oracle

Uniform unrestricted descriptors include the zero direction. On nonzero directions, the
polynomial fit is the exact least-error legal answer selected for the geometric line.
-/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanOracle

open Finset EndToEnd TracialSignDecoding FriedlSudanSampling FriedlSudanProof

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "V" => Fin m → F

/-- The legal least-error table, specialized to the polynomial code. -/
noncomputable def table (d : ℕ) (f : V → F) : Finset V → V → F :=
  best (code F m d) (code_nonempty d) f

lemma table_legal (d : ℕ) (f : V → F) (s : Finset V) : Legal (code F m d) s (table d f s) :=
  (best_table (code F m d) (code_nonempty d) f).choose_spec.1 s

lemma table_min (d : ℕ) (f : V → F) (s : Finset V) (g : V → F)
    (hg : Legal (code F m d) s g) : wordDist s (table d f s) f ≤ wordDist s g f :=
  (best_table (code F m d) (code_nonempty d) f).choose_spec.2 s g hg

private theorem exists_fit (d : ℕ) (f : V → F) {x v : V} (hv : v ≠ 0) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧ ∀ t : F,
      table d f (line x v) (x + t • v) = p.eval t :=
  (legal_iff_univariate hv _).1 (table_legal d f _)

/-- The best-fitting polynomial in descriptor coordinates. The degenerate line is filled with
the constant value of the received word at its basepoint. -/
@[no_expose] noncomputable def fit (d : ℕ) (f : V → F) (p : V × V) : Polynomial F :=
  if hv : p.2 = 0 then Polynomial.C (f p.1) else (exists_fit d f (x := p.1) hv).choose

/-- The fit is always a polynomial of degree at most d, including for zero direction. -/
theorem fit_degree (d : ℕ) (f : V → F) (p : V × V) : (fit d f p).natDegree ≤ d := by
  unfold fit
  split_ifs with h
  · simp
  · exact (exists_fit d f (x := p.1) h).choose_spec.1

/-- Value of the canonical fit on any descriptor coordinate. -/
theorem fit_eval (d : ℕ) (f : V → F) (p : V × V) (t : F) :
    (fit d f p).eval t =
      if p.2 = 0 then f p.1 else table d f (line p.1 p.2) (p.1 + t • p.2) := by
  unfold fit
  split_ifs with h
  · simp
  · exact ((exists_fit d f (x := p.1) h).choose_spec.2 t).symm

/-- Error at a coordinate of a descriptor, not conditional on nonzero direction. -/
noncomputable def fitError (d : ℕ) (f : V → F) (p : V × V) (t : F) : ℝ :=
  mismatch ((fit d f p).eval t) (f (p.1 + t • p.2))

private theorem avg_eq_line {x v : V} (hv : v ≠ 0) (g f : V → F) :
    avg (fun t : F => mismatch (g (x + t • v)) (f (x + t • v))) = wordDist (line x v) g f := by
  unfold avg wordDist
  rw [card_line hv]
  unfold line
  rw [Finset.sum_image (fun i _ j _ hij => line_inj hv hij), ← Finset.mul_sum]
  ring

/-- The mean error of the canonical fit in a nonzero descriptor equals its geometric-line error. -/
theorem fitError_avg (d : ℕ) (f : V → F) (p : V × V) :
    avg (fitError d f p) =
      if p.2 = 0 then 0 else wordDist (line p.1 p.2) (table d f (line p.1 p.2)) f := by
  by_cases hv : p.2 = 0
  · simp [fitError, fit_eval, hv, avg, mismatch]
  · rw [ite_eq_right hv]
    have he : fitError d f p =
        fun t => mismatch (table d f (line p.1 p.2) (p.1 + t • p.2)) (f (p.1 + t • p.2)) := by
      funext t
      simp only [fitError, fit_eval, hv, ite_false]
    rw [he]
    exact avg_eq_line hv _ f

/-- The minimization is exact against every permitted polynomial in descriptor coordinates. -/
theorem fit_minimal (d : ℕ) (f : V → F) (p : V × V) (q : Polynomial F) (hq : q.natDegree ≤ d) :
    avg (fitError d f p) ≤ avg (fun t : F => mismatch (q.eval t) (f (p.1 + t • p.2))) := by
  rw [fitError_avg]
  by_cases hv : p.2 = 0
  · rw [ite_eq_left hv]
    exact div_nonneg (sum_nonneg fun t _ => mismatch_nonneg _ _) (by positivity)
  · rw [ite_eq_right hv]
    obtain ⟨P, hP, he⟩ := extend_univariate (a := p.1) hv hq
    let g := fun x => MvPolynomial.eval x P
    have hg : g ∈ code F m d := by
      simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
      exact ⟨P, hP, fun _ => rfl⟩
    have hlegal : Legal (code F m d) (line p.1 p.2) g := ⟨g, hg, fun _ _ => rfl⟩
    have hsum : avg (fun t : F => mismatch (q.eval t) (f (p.1 + t • p.2))) =
        wordDist (line p.1 p.2) g f := by
      simp_rw [← he]
      exact avg_eq_line hv g f
    rw [hsum]
    exact table_min d f _ g hlegal

omit [Fintype F] [DecidableEq F] in
/-- Move the basepoint while keeping the direction. -/
def shift (t : F) : (V × V) ≃ (V × V) where
  toFun p := (p.1 + t • p.2, p.2)
  invFun p := (p.1 - t • p.2, p.2)
  left_inv _p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _p := Prod.ext (sub_add_cancel _ _) rfl

private theorem line_shift (x v : V) (t : F) : line (x + t • v) v = line x v := by
  ext u
  simp only [mem_line]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨t + s, by simp only [add_smul, add_assoc]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s - t, ?_⟩
    rw [add_assoc, ← add_smul, add_sub_cancel]

/-- The fitted value is unchanged by moving the basepoint to the queried coordinate. -/
theorem fit_eval_shift (d : ℕ) (f : V → F) (p : V × V) (t : F) :
    (fit d f p).eval t = (fit d f (shift t p)).eval 0 := by
  simp only [fit_eval, shift, Equiv.coe_fn_mk, zero_smul, add_zero, line_shift]
  by_cases h : p.2 = 0 <;> simp [h]

/-- The error at parameter t is the zero-coordinate error at the translated descriptor. -/
theorem fitError_shift (d : ℕ) (f : V → F) (p : V × V) (t : F) :
    fitError d f p t = fitError d f (shift t p) 0 := by
  simp only [fitError, fit_eval, shift, Equiv.coe_fn_mk, zero_smul, add_zero, line_shift]
  by_cases hv : p.2 = 0
  · simp [hv]
  · simp [hv]

private theorem avg_flip {A B : Type*} [Fintype A] [Fintype B] (h : A → B → ℝ) :
    avg (fun a => avg (h a)) = avg (fun b => avg (fun a => h a b)) := by
  calc
    _ = avg (fun p : A × B => h p.1 p.2) := (avg_prod _).symm
    _ = avg (fun p : B × A => h p.2 p.1) :=
      avg_equiv (Equiv.prodComm A B) (fun p : B × A => h p.2 p.1)
    _ = _ := avg_prod _

/-- The unrestricted average of the anchor error is exactly the average descriptor error. -/
theorem fitError_anchor_avg (d : ℕ) (f : V → F) :
    avg (fun p => fitError d f p 0) = avg (fun p => avg (fitError d f p)) := by
  rw [avg_flip]
  have h (t : F) : avg (fun p => fitError d f p t) = avg (fun p => fitError d f p 0) := by
    simp_rw [fitError_shift d f _ t]
    exact avg_equiv (shift (m := m) t) (fun p => fitError d f p 0)
  simp only [h]
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  field_simp


private theorem descriptor_fiber_card {s : Finset V} (hs : s ∈ lines) :
    ((univ.filter fun p : V × V => p.2 ≠ 0 ∧ line p.1 p.2 = s).card : ℝ) =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  obtain ⟨a, v, hv, rfl⟩ := mem_lines.mp hs
  have hb : (univ.filter fun p : V × V => p.2 ≠ 0 ∧ line p.1 p.2 = line a v).card =
      (line a v).offDiag.card := by
    apply Finset.card_bij (fun p _ => (p.1, p.1 + p.2))
    · intro p hp
      have h := (mem_filter.mp hp).2
      rw [mem_offDiag, ← h.2]
      refine ⟨mem_line.mpr ⟨0, by simp⟩, mem_line.mpr ⟨1, by simp⟩, ?_⟩
      intro he
      have he' : p.1 + 0 = p.1 + p.2 := by simpa only [add_zero] using he
      exact h.1 (add_left_cancel he').symm
    · intro p _ r _ h
      obtain ⟨hf, hs⟩ := Prod.mk.inj h
      rw [hf] at hs
      exact Prod.ext hf (add_left_cancel hs)
    · intro p hp
      obtain ⟨h₀, h₁, h₂⟩ := mem_offDiag.mp hp
      refine ⟨(p.1, p.2 - p.1), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · exact sub_ne_zero.mpr h₂.symm
      · exact (line_eq hv h₂ h₀ h₁).symm
      · exact Prod.ext rfl (by simp)
  rw [hb, offDiag_card, card_line hv, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring

private theorem sum_descriptor_fibers (f : Finset V → ℝ) :
    (∑ p : V × V, if p.2 = 0 then 0 else f (line p.1 p.2)) =
      ∑ s ∈ lines, (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) * f s := by
  classical
  let D : Finset (V × V) := univ.filter fun p => p.2 ≠ 0
  have h (p : V × V) : (if p.2 ≠ 0 then f (line p.1 p.2) else 0) =
      if p.2 = 0 then 0 else f (line p.1 p.2) := by by_cases hp : p.2 = 0 <;> simp [hp]
  have hD : ∀ p ∈ D, line p.1 p.2 ∈ lines :=
    fun p hp => mem_lines.mpr ⟨p.1, p.2, (mem_filter.mp hp).2, rfl⟩
  rw [← sum_congr rfl (fun p _ => h p), ← Finset.sum_filter]
  change (∑ p ∈ D, f (line p.1 p.2)) = _
  rw [← Finset.sum_fiberwise_of_maps_to hD]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2), sum_const, nsmul_eq_mul]
  have he : D.filter (fun p => line p.1 p.2 = s) =
      (univ.filter fun p : V × V => p.2 ≠ 0 ∧ line p.1 p.2 = s) := by
    ext p
    simp [D]
  rw [he, descriptor_fiber_card hs]

private theorem line_count :
    (lines (F := F) (m := m)).card * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have h := sum_descriptor_fibers (F := F) (m := m) (fun _ => 1)
  have he (p : V × V) : (if p.2 = 0 then (0 : ℝ) else 1) =
      if p.2 ≠ 0 then 1 else 0 := by by_cases hp : p.2 = 0 <;> simp [hp]
  rw [sum_congr rfl (fun p _ => he p), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hset : (univ.filter fun p : V × V => p.2 ≠ 0) =
      (univ : Finset V) ×ˢ (univ.erase (0 : V)) := by
    ext p
    simp
  rw [hset, Finset.card_product, Finset.card_univ, Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ, Nat.cast_mul, Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one] at h
  linear_combination -h

/-- The exact weighted law of geometric lines from unrestricted descriptors. Zero direction
contributes zero, so the lost mass is precisely one over the size of the point space. -/
theorem descriptor_line_average (hm : 1 ≤ m) (f : Finset V → ℝ) :
    avg (fun p : V × V => if p.2 = 0 then 0 else f (line p.1 p.2)) =
      (1 - 1 / (Fintype.card V : ℝ)) * ∑ s, lineLaw s * f s := by
  let N : ℝ := Fintype.card V
  let L : ℝ := (lines (F := F) (m := m)).card
  have hN : N ≠ 0 := by dsimp only [N]; positivity
  have hL : L ≠ 0 := by
    change (((lines (F := F) (m := m)).card : ℕ) : ℝ) ≠ 0
    exact_mod_cast (lines_nonempty (F := F) hm).card_ne_zero
  have hratio : ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) / (N * N) =
      (1 - 1 / N) * (1 / L) := by
    have he := line_count (F := F) (m := m)
    change L * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) = N * (N - 1) at he
    field_simp
    linarith
  unfold avg
  rw [sum_descriptor_fibers, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  change ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) *
    (∑ s ∈ lines, f s) / (N * N) = _
  rw [show ∀ a b c : ℝ, a * b / c = a / c * b by intros; ring, hratio, mul_assoc]
  simp only [lineLaw, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    univ_inter, ← Finset.mul_sum]
  rfl

omit [Field F] [Fintype F] in
private theorem wordDist_count (s : Finset V) (a b : V → F) :
    wordDist s a b = ((s.filter fun x => a x ≠ b x).card : ℝ) / s.card := by
  unfold wordDist mismatch
  have he (x : V) : (if a x = b x then (0 : ℝ) else 1) =
      if a x ≠ b x then 1 else 0 := by by_cases h : a x = b x <;> simp [h]
  simp only [he, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- The mean descriptor error is exactly geometric best loss times the nonzero-direction mass. -/
theorem fitError_avg_bestLoss (hm : 1 ≤ m) (d : ℕ) (f : V → F) :
    avg (fun p => avg (fitError d f p)) =
      (1 - 1 / (Fintype.card V : ℝ)) * bestLoss (code F m d) (code_nonempty d) lineLaw f := by
  simp only [fitError_avg]
  rw [descriptor_line_average hm (fun s => wordDist s (table d f s) f)]
  simp only [wordDist_count, bestLoss, EndToEnd.loss, table]

/-- The zero-parameter test of the exact line oracle has exactly the same scaled best loss. -/
theorem fitError_anchor_bestLoss (hm : 1 ≤ m) (d : ℕ) (f : V → F) :
    avg (fun p => mismatch ((fit d f p).eval 0) (f p.1)) =
      (1 - 1 / (Fintype.card V : ℝ)) * bestLoss (code F m d) (code_nonempty d) lineLaw f := by
  rw [← fitError_avg_bestLoss hm, ← fitError_anchor_avg]
  simp only [fitError, zero_smul, add_zero]


/-- Best-agreeing symbol with the anchor of the unrestricted line oracle. -/
noncomputable def voteLoss (d : ℕ) (f : V → F) (x : V) (a : F) : ℝ :=
  avg (fun v : V => mismatch ((fit d f (x, v)).eval 0) a)

private theorem exists_vote (d : ℕ) (f : V → F) (x : V) :
    ∃ b, ∀ a, voteLoss d f x b ≤ voteLoss d f x a := by
  obtain ⟨b, _, h⟩ := exists_min_image univ (voteLoss d f x) univ_nonempty
  exact ⟨b, fun a => h a (mem_univ _)⟩

/-- The exact self-correction by plurality of all descriptor votes, including zero direction. -/
@[no_expose] noncomputable def correctOracle (d : ℕ) (f : V → F) (x : V) : F :=
  (exists_vote d f x).choose

theorem correctOracle_optimal (d : ℕ) (f : V → F) (x : V) (a : F) :
    voteLoss d f x (correctOracle d f x) ≤ voteLoss d f x a :=
  (exists_vote d f x).choose_spec a

/-- Any symbol with strictly more than half the unrestricted votes is the selected correction. -/
theorem correctOracle_eq_of_majority (d : ℕ) (f : V → F) (x : V) (a : F)
    (ha : voteLoss d f x a < 1 / 2) : correctOracle d f x = a := by
  have hopt := correctOracle_optimal d f x a
  have hsum : avg (fun _ : V => mismatch a (correctOracle d f x)) ≤
      voteLoss d f x a + voteLoss d f x (correctOracle d f x) := by
    unfold voteLoss avg
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (by positivity)
    rw [mismatch_symm ((fit d f (x, v)).eval 0) a]
    exact mismatch_triangle _ _ _
  unfold avg at hsum
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (by positivity : (Fintype.card V : ℝ) ≠ 0)] at hsum
  by_contra he
  rw [mismatch, ite_eq_right (Ne.symm he)] at hsum
  linarith

/-- The correction moves at most twice the unrestricted original descriptor error. -/
theorem correctOracle_moves_le (d : ℕ) (f : V → F) :
    wordDist univ f (correctOracle d f) ≤ 2 * avg (fun p => fitError d f p 0) := by
  let ell := fun x => voteLoss d f x (f x)
  have h (x : V) : mismatch (f x) (correctOracle d f x) ≤ 2 * ell x := by
    have hopt : voteLoss d f x (correctOracle d f x) ≤ ell x := correctOracle_optimal d f x (f x)
    have hsum : avg (fun _ : V => mismatch (f x) (correctOracle d f x)) ≤
        voteLoss d f x (f x) + voteLoss d f x (correctOracle d f x) := by
      unfold voteLoss avg
      rw [← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (by positivity)
      rw [mismatch_symm ((fit d f (x, v)).eval 0) (f x)]
      exact mismatch_triangle _ _ _
    unfold avg at hsum
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm,
      mul_div_cancel_right₀ _ (by positivity : (Fintype.card V : ℝ) ≠ 0)] at hsum
    change _ ≤ ell x + voteLoss d f x (correctOracle d f x) at hsum
    linarith
  have hgoal : avg (fun p => fitError d f p 0) = avg ell := by
    rw [avg_prod]
    simp only [ell, voteLoss, fitError, zero_smul, add_zero]
  rw [hgoal, wordDist, card_univ]
  calc
    _ ≤ ∑ x : V, (1 / (Fintype.card V : ℝ)) * (2 * ell x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)
    _ = _ := by
      unfold avg
      simp only [← Finset.mul_sum]
      ring


/-- The same fit, measured against a different received word. -/
noncomputable def fitAgainst (d : ℕ) (f c : V → F) (p : V × V) (t : F) : ℝ :=
  mismatch ((fit d f p).eval t) (c (p.1 + t • p.2))

/-- The anchor identity also applies to fits measured against a different received word. -/
theorem fitAgainst_anchor_avg (d : ℕ) (f c : V → F) :
    avg (fun p => mismatch ((fit d f p).eval 0) (c p.1)) =
      avg (fun p => avg (fitAgainst d f c p)) := by
  rw [avg_flip]
  have he (t : F) : avg (fun p => fitAgainst d f c p t) =
      avg (fun p => mismatch ((fit d f p).eval 0) (c p.1)) := by
    calc _ = avg (fun p => mismatch ((fit d f (shift t p)).eval 0) (c (shift t p).1)) := by
          unfold avg
          congr 1
          refine sum_congr rfl fun p _ => ?_
          dsimp only [fitAgainst]
          rw [fit_eval_shift d f p t]
          rfl
      _ = _ := avg_equiv (shift (m := m) t) (fun p => mismatch ((fit d f p).eval 0) (c p.1))
  simp only [he]
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  field_simp

/-- Re-fitting a corrected received word only improves upon reusing the old descriptor fits. -/
theorem recompute_le (d : ℕ) (f c : V → F) :
    avg (fun p => fitError d c p 0) ≤
      avg (fun p => mismatch ((fit d f p).eval 0) (c p.1)) := by
  rw [fitError_anchor_avg, fitAgainst_anchor_avg]
  exact div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
    fit_minimal d c p (fit d f p) (fit_degree d f p)) (by positivity)

/-- Any contraction proved for the old fits against the new received word transfers without
loss to the geometric best-loss functional. -/
theorem contraction_transfer (hm : 1 ≤ m) (d : ℕ) (f c : V → F) {r : ℝ}
    (h : avg (fun p => mismatch ((fit d f p).eval 0) (c p.1)) ≤
      r * avg (fun p => fitError d f p 0)) :
    bestLoss (code F m d) (code_nonempty d) lineLaw c ≤
      r * bestLoss (code F m d) (code_nonempty d) lineLaw f := by
  have he := (recompute_le d f c).trans h
  rw [fitError_anchor_avg d c, fitError_avg_bestLoss hm, fitError_anchor_avg d f,
    fitError_avg_bestLoss hm] at he
  have hsize : (2 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (lineLaw_isPairLaw (F := F) hm).two_le_card
  have hfac : (0 : ℝ) < 1 - 1 / Fintype.card V := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  exact (mul_le_mul_iff_of_pos_left hfac).mp (by simpa only [mul_left_comm r] using he)

end Papers.LowTotalDegree.FriedlSudanOracle
