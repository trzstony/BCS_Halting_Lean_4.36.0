module

public import Papers.LowTotalDegree.EndToEnd
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-! Exact soundness of the classical affine-line test, independent of positive-loss bounds. -/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Finset MvPolynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

private def projDeg (S : Finset (Fin m)) (s : Fin m →₀ ℕ) : ℕ := ∑ i ∈ S, s i

private noncomputable def slice (P : MvPolynomial (Fin m) F) (S : Finset (Fin m))
    (k : ℕ) : MvPolynomial (Fin m) F :=
  ∑ s ∈ P.support.filter (fun s => projDeg S s = k), monomial s (P.coeff s)

omit [Fintype F] [DecidableEq F] in
private lemma slice_coeff (P : MvPolynomial (Fin m) F) (S : Finset (Fin m)) (s : Fin m →₀ ℕ)
    (k : ℕ) : (slice P S k).coeff s =
      if s ∈ P.support.filter (fun t => projDeg S t = k) then P.coeff s else 0 := by
  classical
  rw [slice, coeff_sum]
  simp only [coeff_monomial, sum_ite_eq']

omit [Fintype F] [DecidableEq F] in
private lemma slice_support (P : MvPolynomial (Fin m) F) (S : Finset (Fin m)) (k : ℕ) :
    (slice P S k).support ⊆ P.support := by
  classical
  intro s hs
  by_contra h
  exact (mem_support_iff.mp hs) (by simp [slice_coeff, h])

private noncomputable def sampleLine (P : MvPolynomial (Fin m) F) (S : Finset (Fin m))
    (u : Fin m → F) : Polynomial F :=
  ∑ s ∈ P.support, Polynomial.C (eval u (monomial s (P.coeff s))) *
    Polynomial.X ^ projDeg S s

omit [Fintype F] [DecidableEq F] in
private lemma sampleLine_coeff (P : MvPolynomial (Fin m) F) (S : Finset (Fin m))
    (u : Fin m → F) (k : ℕ) : (sampleLine P S u).coeff k = eval u (slice P S k) := by
  classical
  rw [sampleLine, slice, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := k)]

omit [Fintype F] [DecidableEq F] in
private lemma eval_sampleLine (P : MvPolynomial (Fin m) F) (S : Finset (Fin m))
    (u : Fin m → F) (t : F) :
    (sampleLine P S u).eval t = eval (fun i => if i ∈ S then t * u i else u i) P := by
  classical
  let v (i : Fin m) := if i ∈ S then t * u i else u i
  conv_rhs => rw [← support_sum_monomial_coeff P]
  rw [sampleLine, Polynomial.eval_finsetSum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eval_monomial]
  have he : ∀ i : Fin m, v i ^ s i = (u i ^ s i) * (if i ∈ S then t ^ s i else 1) := by
    intro i
    by_cases hi : i ∈ S <;> simp [v, hi, mul_pow, mul_comm]
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change (P.coeff s * ∏ i, u i ^ s i) * t ^ projDeg S s = P.coeff s * ∏ i, v i ^ s i
  rw [show (∏ i, v i ^ s i) = (∏ i, u i ^ s i) * ∏ i, if i ∈ S then t ^ s i else 1 by
    simp only [he, Finset.prod_mul_distrib]]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_pow_eq_pow_sum, projDeg, mul_assoc]

omit [DecidableEq F] in
private lemma projected_degree_le {P : MvPolynomial (Fin m) F}
    (hred : P ∈ restrictDegree (Fin m) F (Fintype.card F - 1))
    (hd : d < Fintype.card F)
    (hline : ∀ a v : Fin m → F, ∃ Q : Polynomial F, Q.natDegree ≤ d ∧
      ∀ t, Q.eval t = eval (fun i => a i + t * v i) P)
    (S : Finset (Fin m)) (hmax : ∀ s ∈ P.support, projDeg S s < Fintype.card F) :
    ∀ s ∈ P.support, projDeg S s ≤ d := by
  classical
  intro s hs
  set k := projDeg S s
  have hS : slice P S k ≠ 0 := by
    intro hz
    have hs' := slice_coeff P S s k
    have hm : s ∈ P.support.filter (fun t => projDeg S t = k) :=
      mem_filter.mpr ⟨hs, rfl⟩
    simp only [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hm, ite_true] at hs'
    exact (mem_support_iff.mp hs) hs'.symm
  have hSr : slice P S k ∈ restrictDegree (Fin m) F (Fintype.card F - 1) := by
    rw [mem_restrictDegree] at hred ⊢
    exact fun t ht i => hred t (slice_support P S k ht) i
  obtain ⟨u, hu⟩ : ∃ u, eval u (slice P S k) ≠ 0 := by
    by_contra! hh
    exact hS (eq_zero_of_eval_eq_zero (Fin m) F _ hh hSr)
  let a (i : Fin m) : F := if i ∈ S then 0 else u i
  let v (i : Fin m) : F := if i ∈ S then u i else 0
  obtain ⟨Q, hQ, hEval⟩ := hline a v
  have he (t : F) : (sampleLine P S u).eval t = Q.eval t := by
    rw [eval_sampleLine, hEval t]
    have hh : (fun i : Fin m => if i ∈ S then t * u i else u i) =
        (fun i => a i + t * v i) := by
      funext i
      by_cases hi : i ∈ S <;> simp [a, v, hi]
    rw [hh]
  have hdeg : (sampleLine P S u).natDegree < Fintype.card F := by
    have hh : (sampleLine P S u).natDegree ≤ Fintype.card F - 1 := by
      unfold sampleLine
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hmax t ht; omega)
    have hq := Fintype.card_pos (α := F)
    omega
  have heq : sampleLine P S u = Q :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id he
      (max_lt hdeg (hQ.trans_lt hd))
  have hc : Q.coeff k ≠ 0 := by rw [← heq, sampleLine_coeff]; exact hu
  exact (Polynomial.le_natDegree_of_ne_zero hc).trans hQ

omit [DecidableEq F] in
/-- A reduced multivariate polynomial whose every affine-line restriction has degree at most
d as a function has total degree at most d if q is strictly larger than 2d. -/
theorem totalDegree_le_of_line_evaluations {P : MvPolynomial (Fin m) F}
    (hred : P ∈ restrictDegree (Fin m) F (Fintype.card F - 1))
    (hq : 2 * d + 1 ≤ Fintype.card F)
    (hline : ∀ a v : Fin m → F, ∃ Q : Polynomial F, Q.natDegree ≤ d ∧
      ∀ t, Q.eval t = eval (fun i => a i + t * v i) P) :
    P.totalDegree ≤ d := by
  classical
  have hd : d < Fintype.card F := by omega
  have hi (i : Fin m) (s : Fin m →₀ ℕ) (hs : s ∈ P.support) : s i ≤ d := by
    have hmax : ∀ t ∈ P.support, projDeg {i} t < Fintype.card F := by
      intro t ht
      have := (mem_restrictDegree (Fin m) P _).mp hred t ht i
      have hp := Fintype.card_pos (α := F)
      simp only [projDeg, sum_singleton]
      omega
    simpa [projDeg] using projected_degree_le hred hd hline {i} hmax s hs
  by_contra! ht
  let bad := (univ : Finset (Finset (Fin m))).filter
    (fun S => ∃ s ∈ P.support, d < projDeg S s)
  have hbad : bad.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    by_contra! h
    apply (not_le.mpr ht)
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact h s hs
  obtain ⟨S, hS, hmin⟩ := bad.exists_min_image Finset.card hbad
  obtain ⟨s, hs, hsd⟩ := (mem_filter.mp hS).2
  obtain ⟨i, hiS⟩ : S.Nonempty := by
    by_contra! hempty
    simp [hempty, projDeg] at hsd
  have hDel : ∀ t ∈ P.support, projDeg (S.erase i) t ≤ d := by
    intro t ht'
    by_contra! hd'
    have hB : S.erase i ∈ bad := mem_filter.mpr ⟨mem_univ _, t, ht', hd'⟩
    have := hmin _ hB
    have := card_erase_lt_of_mem hiS
    omega
  have hmax : ∀ t ∈ P.support, projDeg S t < Fintype.card F := by
    intro t ht'
    have hsum := Finset.sum_erase_add S (fun j => t j) hiS
    change projDeg (S.erase i) t + t i = projDeg S t at hsum
    have h1 := hDel t ht'
    have h2 := hi i t ht'
    omega
  exact (not_le.mpr hsd) (projected_degree_le hred hd hline S hmax s hs)


/-- At zero symbol loss, the global word is an exact low-total-degree polynomial. This is the
zero-error endpoint needed to extend positive-loss classical decoding to all losses. -/
theorem mem_code_of_zero_line_loss (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (g : Finset (Fin m → F) → (Fin m → F) → F)
    (hg : ∀ S, lineLaw S ≠ 0 → Legal (code F m d) S (g S)) (f : (Fin m → F) → F)
    (h0 : loss lineLaw g f = 0) : f ∈ code F m d := by
  classical
  have hμ := lineLaw_isPairLaw (F := F) hm
  have hl (S : Finset (Fin m → F)) (hS : lineLaw S ≠ 0) (x : Fin m → F) (hx : x ∈ S) :
      g S x = f x := by
    have hTerm (T : Finset (Fin m → F)) :
        0 ≤ lineLaw T * (((T.filter (fun x => g T x ≠ f x)).card : ℝ) / T.card) :=
      mul_nonneg (hμ.nonneg T) (by positivity)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => hTerm T)).mp h0 S
      (mem_univ S)
    have hCard : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨x, hx⟩
    have he : (S.filter (fun y => g S y ≠ f y)).card = 0 := by
      have hS' : (S.card : ℝ) ≠ 0 := by exact_mod_cast hCard
      have ht := (mul_eq_zero.mp hzero).resolve_left hS
      exact_mod_cast (div_eq_zero_iff.mp ht).resolve_right hS'
    by_contra hneq
    exact (Finset.card_ne_zero.mpr ⟨x, mem_filter.mpr ⟨hx, hneq⟩⟩) he
  have hmem : f ∈ (restrictDegree (Fin m) F (Fintype.card F - 1)).map (evalₗ F (Fin m)) := by
    rw [map_restrict_dom_evalₗ]
    exact Submodule.mem_top
  obtain ⟨P, hP, hPf⟩ := Submodule.mem_map.mp hmem
  have hf (x : Fin m → F) : eval x P = f x := congrFun hPf x
  have hline (a v : Fin m → F) : ∃ Q : Polynomial F, Q.natDegree ≤ d ∧
      ∀ t, Q.eval t = eval (fun i => a i + t * v i) P := by
    by_cases hv : v = 0
    · subst v
      refine ⟨Polynomial.C (f a), by simp, fun t => ?_⟩
      simpa using (hf a).symm
    · have hS : line a v ∈ lines := mem_lines.mpr ⟨a, v, hv, rfl⟩
      have hμS : lineLaw (line a v) ≠ 0 := by
        rw [lineLaw, ite_eq_left hS]
        have hN : (0 : ℝ) < (lines (F := F) (m := m)).card := by
          exact_mod_cast (Finset.card_pos.mpr ⟨line a v, hS⟩)
        positivity
      obtain ⟨Q, hQ, hEval⟩ := legal_restrict (hg (line a v) hμS)
      refine ⟨Q, hQ, fun t => ?_⟩
      rw [← hEval t, hl _ hμS _ (mem_line.mpr ⟨t, rfl⟩), ← hf]
      rfl
  have hdeg := totalDegree_le_of_line_evaluations hP hq hline
  exact mem_filter.mpr ⟨mem_univ _, P, hdeg, fun x => (hf x).symm⟩

end Papers.LowTotalDegree.EndToEnd
