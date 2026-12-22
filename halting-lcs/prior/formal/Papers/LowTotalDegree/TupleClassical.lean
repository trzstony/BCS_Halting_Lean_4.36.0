module

public import Papers.LowTotalDegree.DiagonalSampling
import Mathlib.Tactic

/-! Scalar-to-tuple transfer for the deterministic decoding hypothesis of
`main.tex`, Lemma "Simultaneous total degree". The alphabet is the full tuple:
a disagreement in any component counts as one rejection. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd DiagonalSampling MvPolynomial

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Sym" => (I → F)

/-- A codeword is a tuple whose components have total degree at most `d`. -/
noncomputable def tupleCode (F I : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (m d : ℕ) : Finset ((Fin m → F) → I → F) := by
  classical
  exact univ.filter fun g => ∀ i, (fun x => g x i) ∈ EndToEnd.code F m d

@[simp] theorem mem_tupleCode (g : Pt → Sym) :
    g ∈ tupleCode F I m d ↔ ∀ i, (fun x => g x i) ∈ EndToEnd.code F m d := by
  simp [tupleCode]

/-- Evaluation of a linear functional, represented by its coordinates in the dual basis. -/
def dot (l a : Sym) : F := ∑ i, l i * a i

omit [Fintype F] [DecidableEq F] [DecidableEq I] in
theorem dot_add (l l' a : Sym) : dot (l + l') a = dot l a + dot l' a := by
  simp [dot, add_mul, sum_add_distrib]

omit [Fintype F] [DecidableEq F] [DecidableEq I] in
theorem dot_smul (c : F) (l a : Sym) : dot (c • l) a = c * dot l a := by
  simp [dot, mul_assoc, Finset.mul_sum]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem dot_single (i : I) (a : Sym) : dot (Pi.single i 1) a = a i := by
  classical
  simp [dot, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

omit [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] in
private theorem degree_sum_le (s : Finset I) (p : I → MvPolynomial (Fin m) F)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ d) : (∑ i ∈ s, p i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem dot_mem_code (l : Sym) {g : Pt → Sym} (hg : g ∈ tupleCode F I m d) :
    (fun x => dot l (g x)) ∈ EndToEnd.code F m d := by
  classical
  have hs (i : I) := (mem_tupleCode g).mp hg i
  simp only [EndToEnd.code, mem_filter, mem_univ, true_and] at hs ⊢
  choose p hd hp using hs
  refine ⟨∑ i, l i • p i, degree_sum_le _ _ fun i _ =>
    (totalDegree_smul_le _ _).trans (hd i), ?_⟩
  intro x
  simp [dot, hp, map_sum]

theorem dot_legal (l : Sym) {s : Finset Pt} {g : Pt → Sym}
    (hg : Legal (tupleCode F I m d) s g) :
    Legal (EndToEnd.code F m d) s (fun x => dot l (g x)) := by
  obtain ⟨p, hp, he⟩ := hg
  exact ⟨_, dot_mem_code l hp, fun x hx => congrArg (dot l) (he x hx)⟩

/-- Indicator of disagreement, with real values for use in averages. -/
noncomputable def err {A : Type*} (a b : A) : ℝ := by
  classical
  exact if a = b then 0 else 1

theorem avg_err_card {X A : Type*} (s : Finset X) (f g : X → A)
    [DecidablePred fun x => f x ≠ g x] :
    avg s (fun x => err (f x) (g x)) = ((s.filter fun x => f x ≠ g x).card : ℝ) / s.card := by
  classical
  unfold avg
  congr 1
  calc
    _ = ∑ x ∈ s, (if f x ≠ g x then (1 : ℝ) else 0) :=
      sum_congr rfl fun x _ => by by_cases h : f x = g x <;> simp [err, h]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem avg_err_le_one {X A : Type*} (s : Finset X) (f g : X → A) :
    avg s (fun x => err (f x) (g x)) ≤ 1 := by
  classical
  rw [avg_err_card]
  by_cases h : s.card = 0
  · simp [h]
  exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    (by exact_mod_cast card_filter_le _ _)

omit [Fintype F] [DecidableEq F] [DecidableEq I] in
private theorem avg_err_dot_le (s : Finset Pt) (l : Sym) (f g : Pt → Sym) :
    avg s (fun x => err (dot l (f x)) (dot l (g x))) ≤ avg s (fun x => err (f x) (g x)) := by
  classical
  refine avg_mono _ fun x _ => ?_
  by_cases h : f x = g x
  · simp [err, h]
  · simp only [err, h, ite_false]
    split <;> norm_num

omit [Fintype F] [DecidableEq F] [DecidableEq I] in
private theorem err_pair {a b : Sym} {l e : Sym} (hne : dot e a ≠ dot e b) :
    (1 : ℝ) ≤ err (dot l a) (dot l b) + err (dot (l + e) a) (dot (l + e) b) := by
  by_cases h : dot l a = dot l b
  · have h' : dot (l + e) a ≠ dot (l + e) b := by simpa [dot_add, h] using hne
    simp [err, h, h']
  · simp only [err, h, ite_false]
    split <;> norm_num

omit [DecidableEq F] in
/-- A uniform functional detects every nonzero difference with probability at least one half.
Pairing by a coordinate functional gives this bound without requiring a count of the fibers. -/
theorem err_le_twice_avg_dot (a b : Sym) :
    err a b ≤ 2 * avg univ (fun l : Sym => err (dot l a) (dot l b)) := by
  classical
  by_cases he : a = b
  · simp [err, he, avg]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! hn
      exact he (funext hn)
    let e : Sym := Pi.single i 1
    have hne : dot e a ≠ dot e b := by simpa [e] using hi
    let E : Sym ≃ Sym := Equiv.addRight e
    have hp : avg univ (fun l : Sym => err (dot (l + e) a) (dot (l + e) b)) =
        avg univ (fun l : Sym => err (dot l a) (dot l b)) := by
      unfold avg
      congr 1
      exact E.sum_comp (fun l => err (dot l a) (dot l b))
    have h := avg_mono (univ : Finset Sym) (fun l _ => err_pair (l := l) hne)
    rw [avg_const univ_nonempty, avg_add, hp] at h
    have eab : err a b = 1 := by simp [err, he]
    rw [eab]
    linarith

private theorem err_le_add3 {A : Type*} {a b u v w x y z : A}
    (h : u = v → w = x → y = z → a = b) :
    err a b ≤ err u v + (err w x + err y z) := by
  classical
  unfold err
  split_ifs <;> norm_num
  solve_by_elim

private theorem err_le_add2 {A : Type*} {a b u v w x : A}
    (h : u = v → w = x → a = b) :
    err a b ≤ err u v + err w x := by
  have hh := err_le_add3 (y := a) (z := a) (fun h₁ h₂ _ => h h₁ h₂)
  simpa only [show err a a = 0 by simp [err], add_zero] using hh

omit [DecidableEq F] [Fintype I] [DecidableEq I] in
private theorem scalar_separation (hq : 2 * d + 1 ≤ Fintype.card F)
    {p p' : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) (hp' : p'.totalDegree ≤ d)
    (hne : p ≠ p') :
    (1 : ℝ) / 2 < avg univ (fun x : Pt => err (eval x p) (eval x p')) := by
  classical
  have hroot := root_fraction_le (sub_ne_zero.mpr hne)
  simp only [map_sub, sub_eq_zero] at hroot
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hd : ((p - p').totalDegree : ℝ) ≤ d := by
    exact_mod_cast (totalDegree_sub _ _).trans (max_le hp hp')
  have hsum : avg univ (fun x : Pt => err (eval x p) (eval x p')) +
      avg univ (fun x : Pt => if eval x p = eval x p' then 1 else 0) = 1 := by
    rw [← avg_add]
    have he : (fun x : Pt => err (eval x p) (eval x p') +
        if eval x p = eval x p' then 1 else 0) = fun _ => (1 : ℝ) := by
      funext x
      by_cases h : eval x p = eval x p' <;> simp [err, h]
    rw [he, avg_const univ_nonempty]
  have hz : avg univ (fun x : Pt => if eval x p = eval x p' then 1 else 0) =
      ((univ.filter fun x : Pt => eval x p = eval x p').card : ℝ) /
        (Fintype.card F : ℝ) ^ m := by
    simp only [avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_univ,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hq' : (2 * d + 1 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hdeg : ((p - p').totalDegree : ℝ) / Fintype.card F < 1 / 2 := by
    rw [div_lt_iff₀ hq0]
    linarith
  rw [hz] at hsum
  linarith [hroot.trans_lt hdeg]

/-- The scalar classical decoding bound with constant `R` lifts to the tuple with
constant `6R`, uniformly over its length. -/
theorem classical_tuple (hq : 2 * d + 1 ≤ Fintype.card F)
    {R : ℝ} (hR : 0 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R) :
    EndToEnd.Classical (tupleCode F I m d) lineLaw (6 * R) := by
  classical
  intro g hg f
  let u := loss (lineLaw (F := F) (m := m)) g f
  have hdecode (l : Sym) : ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧
      avg univ (fun x : Pt => err (eval x p) (dot l (f x))) ≤ R * u := by
    obtain ⟨w, hw, he⟩ := hcl (fun s x => dot l (g s x)) (fun s hs => dot_legal l (hg s hs))
      (fun x => dot l (f x))
    simp only [EndToEnd.code, mem_filter, mem_univ, true_and] at hw
    obtain ⟨p, hdeg, hp⟩ := hw
    refine ⟨p, hdeg, ?_⟩
    simp_rw [← hp]
    rw [← card_univ, ← avg_err_card] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hR)
    dsimp only [u, loss]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ?_
    · rw [← avg_err_card, ← avg_err_card]
      exact avg_err_dot_le s l (g s) f
    · by_cases hs : s ∈ (lines : Finset (Finset Pt)) <;> simp [lineLaw, hs]
  choose p hp he using hdecode
  by_cases hsmall : R * u < 1 / 6
  · have hadd (l l' : Sym) : p (l + l') = p l + p l' := by
      by_contra hn
      have hsep := scalar_separation hq (hp (l + l'))
        ((totalDegree_add _ _).trans (max_le (hp l) (hp l'))) hn
      have hnear := avg_mono (univ : Finset Pt) (f := fun x =>
        err (eval x (p (l + l'))) (eval x (p l + p l'))) (g := fun x =>
          err (eval x (p (l + l'))) (dot (l + l') (f x)) +
            (err (eval x (p l)) (dot l (f x)) + err (eval x (p l')) (dot l' (f x))))
        (by
          intro x _
          exact err_le_add3 fun h₁ h₂ h₃ => by
            rw [map_add, h₁, h₂, h₃, dot_add])
      rw [avg_add, avg_add] at hnear
      linarith [he (l + l'), he l, he l']
    have hsmul (c : F) (l : Sym) : p (c • l) = c • p l := by
      by_contra hn
      have hsep := scalar_separation hq (hp (c • l))
        ((totalDegree_smul_le _ _).trans (hp l)) hn
      have hnear := avg_mono (univ : Finset Pt) (f := fun x =>
        err (eval x (p (c • l))) (eval x (c • p l))) (g := fun x =>
          err (eval x (p (c • l))) (dot (c • l) (f x)) +
            err (eval x (p l)) (dot l (f x))) (by
        intro x _
        exact err_le_add2 fun h₁ h₂ => by
          rw [smul_eval, h₁, h₂, dot_smul])
      rw [avg_add] at hnear
      linarith [he (c • l), he l]
    let P : Sym →ₗ[F] MvPolynomial (Fin m) F :=
      { toFun := p
        map_add' := hadd
        map_smul' := hsmul }
    let w : Pt → Sym := fun x i => eval x (p (Pi.single i 1))
    have hw : w ∈ tupleCode F I m d := by
      rw [mem_tupleCode]
      intro i
      simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
      exact ⟨_, hp (Pi.single i 1), fun _ => rfl⟩
    refine ⟨w, hw, ?_⟩
    have hdot (l : Sym) (x : Pt) : dot l (w x) = eval x (p l) := by
      have hs : l = ∑ i, l i • Pi.single i (1 : F) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      conv_rhs => rw [show p l = P l from rfl, hs]
      simp [P, w, dot]
    have hnear := avg_mono (univ : Finset Pt) (fun x _ => err_le_twice_avg_dot (w x) (f x))
    rw [avg_scale, avg_swap] at hnear
    have hbound : avg univ (fun l : Sym => avg univ (fun x : Pt =>
        err (dot l (w x)) (dot l (f x)))) ≤ R * u := by
      calc
        _ ≤ avg (univ : Finset Sym) (fun _ => R * u) :=
          avg_mono _ fun l _ => by simpa only [hdot] using he l
        _ = _ := avg_const univ_nonempty _
    have hu : 0 ≤ R * u := by
      have hz := avg_nonneg (univ : Finset Pt)
        (fun x _ => show 0 ≤ err (eval x (p 0)) (dot 0 (f x)) by
          unfold err; split <;> norm_num)
      exact hz.trans (he 0)
    rw [← card_univ, ← avg_err_card]
    change _ ≤ 6 * R * u
    calc
      _ ≤ 2 * (R * u) := hnear.trans (by linarith)
      _ ≤ _ := by linarith
  · have hn := (code_nonempty (F := F) (m := m) d).choose_spec
    let w : Pt → Sym := fun x _ => (code_nonempty (F := F) (m := m) d).choose x
    refine ⟨w, (mem_tupleCode w).mpr fun _ => hn, ?_⟩
    have hb := avg_err_le_one (univ : Finset Pt) w f
    rw [← card_univ, ← avg_err_card]
    change _ ≤ 6 * R * u
    exact hb.trans (by linarith)

end Papers.LowTotalDegree.Tuple
