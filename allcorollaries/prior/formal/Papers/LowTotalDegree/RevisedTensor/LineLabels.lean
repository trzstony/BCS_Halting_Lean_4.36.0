module

public import Papers.LowTotalDegree.EndToEnd
import Mathlib.Tactic

/-! The outcome encoding in Theorem 1.1 preserves equality of polynomials. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset EndToEnd

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

omit [DecidableEq F] in
/-- Agreement on every point determines the polynomial in the theorem's degree range. -/
theorem eval_injective_bounded (hq : d < Fintype.card F)
    {p r : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) (hr : r.totalDegree ≤ d)
    (he : ∀ x, MvPolynomial.eval x p = MvPolynomial.eval x r) : p = r := by
  classical
  by_contra hne
  have hdeg := (MvPolynomial.totalDegree_sub p r).trans (max_le hp hr)
  have hroot := root_fraction_le (sub_ne_zero.mpr hne)
  have hz (x : Fin m → F) : MvPolynomial.eval x (p - r) = 0 := by
    rw [map_sub, he x, sub_self]
  have hcard : (0 : ℝ) < Fintype.card F := by exact_mod_cast (show 0 < Fintype.card F by omega)
  simp only [hz, filter_true, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    div_self (ne_of_gt (pow_pos hcard m))] at hroot
  have hlt : ((p - r).totalDegree : ℝ) < Fintype.card F := by exact_mod_cast (hdeg.trans_lt hq)
  exact (not_lt_of_ge hroot) ((div_lt_one hcard).mpr hlt)

/-- The code's evaluation-word outcome is the unique degree-bounded polynomial it encodes. -/
theorem code_label_unique (hq : d < Fintype.card F) (w : {w // w ∈ EndToEnd.code F m d}) :
    ∃! p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧
      ∀ x, w.1 x = MvPolynomial.eval x p := by
  classical
  have hw := w.2
  simp only [EndToEnd.code, mem_filter, mem_univ, true_and] at hw
  obtain ⟨p, hp, he⟩ := hw
  exact ⟨p, ⟨hp, he⟩, fun r ⟨hr, h⟩ =>
    eval_injective_bounded hq hr hp fun x => (h x).symm.trans (he x)⟩

omit [Fintype F] [DecidableEq F] in
/-- Two degree-bounded line answers coincide as polynomials exactly when their full lines
agree. Here the affine coordinate is fixed, so equality is independent of unused labels. -/
theorem line_labels_eq_iff [Fintype F] (hq : d < Fintype.card F)
    {p r : Polynomial F} (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d) :
    p = r ↔ ∀ t : F, p.eval t = r.eval t := by
  refine ⟨fun h _ => congrArg _ h, ?_⟩
  classical
  intro h
  by_contra hne
  have ha := card_agree_le hp hr hne
  simp [h, Nat.not_le.mpr hq] at ha

end Papers.LowTotalDegree.RevisedTensor
