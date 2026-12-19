module

public import Papers.LowTotalDegree.BCSHalting.ExecutableFreePolynomial
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! A primitive-recursion proof for list polynomial multiplication and
characteristic-two coefficient equality. List parity agrees with the
existing finite-set normalizer. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveFreePolynomial

open Primrec ExecutableFreePolynomial

variable {Γ : Type}

def odd [DecidableEq Γ] (w : List Γ) (p : Poly Γ) : Bool :=
  p.foldr (fun v b => if v = w then !b else b) false

private theorem odd_spec [DecidableEq Γ] (w : List Γ) (p : Poly Γ) :
    odd w p = true ↔ w ∈ support p := by
  induction p with
  | nil => simp [odd, support]
  | cons v p ih =>
    change (if v = w then !(odd w p) else odd w p) = true ↔ w ∈ support (v :: p)
    by_cases h : v = w
    · subst v
      by_cases hm : w ∈ support p
      · simp [support, hm, ih.mpr hm]
      · have hb := Bool.eq_false_iff.mpr (fun ht => hm (ih.mp ht))
        simp [support, hm, hb]
    · by_cases hv : v ∈ support p <;> simp [support, h, Ne.symm h, ih, hv]

private theorem mem_of_mem_support [DecidableEq Γ] {w : List Γ} {p : Poly Γ}
    (h : w ∈ support p) : w ∈ p := by
  induction p with
  | nil => simp [support] at h
  | cons v p ih =>
    by_cases he : w = v
    · simp [he]
    · by_cases hv : v ∈ support p
      · have hm := (Finset.mem_erase.mp (by simpa [support, hv] using h)).2
        exact List.mem_cons_of_mem _ (ih hm)
      · have hm : w ∈ support p := by simpa [support, hv, he] using h
        exact List.mem_cons_of_mem _ (ih hm)

def paritySame [DecidableEq Γ] (p q : Poly Γ) : Bool :=
  (p ++ q).all fun w => decide (odd w p = odd w q)

theorem paritySame_eq [DecidableEq Γ] (p q : Poly Γ) : paritySame p q = same p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [paritySame, List.all_eq_true, decide_eq_true_eq, same, Finset.ext_iff]
  constructor
  · intro h w
    have le (hx : w ∈ support p) : w ∈ support q := by
      have hw := h w (List.mem_append_left q (mem_of_mem_support hx))
      rw [← odd_spec, ← hw]
      exact (odd_spec w p).mpr hx
    have ge (hx : w ∈ support q) : w ∈ support p := by
      have hw := h w (List.mem_append_right p (mem_of_mem_support hx))
      rw [← odd_spec, hw]
      exact (odd_spec w q).mpr hx
    exact ⟨le, ge⟩
  · intro h w _
    exact Bool.eq_iff_iff.mpr ((odd_spec w p).trans ((h w).trans (odd_spec w q).symm))

variable [Primcodable Γ]

theorem product_rec : Primrec₂ (product (Γ := Γ)) :=
  list_flatMap fst (list_map (snd.comp fst) (list_append.comp (snd.comp fst) snd))

private theorem odd_rec [DecidableEq Γ] : Primrec₂ (odd (Γ := Γ)) := by
  have h : Primrec fun a : (List Γ × Poly Γ) × (List Γ × Bool) =>
      if a.2.1 = a.1.1 then !a.2.2 else a.2.2 :=
    Primrec.ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst))
      (Primrec.not.comp (snd.comp snd)) (snd.comp snd)
  exact list_foldr snd (const false) h.to₂

theorem same_rec [DecidableEq Γ] : Primrec₂ (same (Γ := Γ)) := by
  apply Primrec₂.of_eq (f := paritySame (Γ := Γ)) _ paritySame_eq
  refine list_all (list_append.comp fst snd) ?_
  exact ((Primrec.eq.comp ((odd_rec (Γ := Γ)).comp snd (fst.comp fst))
    (odd_rec.comp snd (snd.comp fst))).decide).to₂

end Papers.LowTotalDegree.BCSHalting.PrimitiveFreePolynomial
