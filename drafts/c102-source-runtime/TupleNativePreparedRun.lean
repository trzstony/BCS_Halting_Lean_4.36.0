module

public import Papers.LowTotalDegree.TupleNativePreparedCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic

/-! A polynomial-time certificate for repeatedly executing a finite-symbol machine
from arbitrary serialized prepared work tapes, with a unary clock. The certificate
keeps the complete final control, tape contents and output. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM Cslib Cslib.Turing

variable {k : ℕ} {Sym Q : Type} [Finite Sym] [Finite Q]

private theorem nativePreparedTape_le_code (tape : BiTape Sym) :
    tape.spaceUsed ≤ (encBiTape (encFinite Sym) tape).length := by
  have hl := SizedListEncoding.length_le (encA := encOption (encFinite Sym))
    (encL := encList (encOption (encFinite Sym))) tape.left.toList
  have hr := SizedListEncoding.length_le (encA := encOption (encFinite Sym))
    (encL := encList (encOption (encFinite Sym))) tape.right.toList
  simp only [encBiTape_apply, length_encPair, encStackTape_apply, BiTape.spaceUsed]
  change 1 + tape.left.toList.length + tape.right.toList.length ≤ _
  omega

private theorem nativePreparedTape_le (c : NativePreparedState k Sym Q) (j : Fin k) :
    (c.2.1 j).spaceUsed ≤ (nativePreparedEncoding c).length := by
  have h := (nativePreparedTape_le_code (c.2.1 j)).trans
    (length_le_encPi (encBiTape (encFinite Sym)) c.2.1 j)
  unfold nativePreparedEncoding
  simp only [length_encPair]
  omega

private theorem nativePreparedOutput_le (c : NativePreparedState k Sym Q) :
    c.2.2.length ≤ (nativePreparedEncoding c).length := by
  have h := SizedListEncoding.length_le (encA := encFinite Sym)
    (encL := encList (encFinite Sym)) c.2.2
  unfold nativePreparedEncoding
  simp only [length_encPair]
  omega

private theorem nativePreparedEncoding_le (c : NativePreparedState k Sym Q) (B : ℕ)
    (hw : ∀ j, (c.2.1 j).spaceUsed ≤ B) (ho : c.2.2.length ≤ B) :
    (nativePreparedEncoding c).length ≤
      2 * Nat.card (Option Q) + 2 * k * (8 * (Nat.card Sym + 2) * B + 1) +
        (2 * Nat.card Sym + 1) * B + 2 := by
  have hs := (length_encFinite_lt c.1).le
  have htape (j : Fin k) : (encBiTape (encFinite Sym) (c.2.1 j)).length ≤
      4 * (Nat.card Sym + 2) * B :=
    (length_encBiTape_le (encFinite Sym) _ (fun a => (length_encFinite_lt a).le)).trans
      (Nat.mul_le_mul_left _ (hw j))
  have hwork := length_encPi_le (encBiTape (encFinite Sym)) c.2.1 htape
  have hout := (length_encList_le (encFinite Sym) c.2.2
    (fun s _ => (length_encFinite_lt s).le)).trans (Nat.mul_le_mul_right _ ho)
  simp only [Fintype.card_fin] at hwork
  unfold nativePreparedEncoding
  simp only [length_encPair]
  nlinarith

omit [Finite Sym] [Finite Q] in
private theorem nativePreparedStep_growth (M : MultiTapeTM k Sym Q)
    (c : NativePreparedState k Sym Q) :
    (∀ j, ((nativePreparedStep M c).2.1 j).spaceUsed ≤ (c.2.1 j).spaceUsed + 1) ∧
      (nativePreparedStep M c).2.2.length ≤ c.2.2.length + 1 := by
  unfold nativePreparedStep nativePreparedRead
  dsimp only
  cases c.1 with
  | none => exact ⟨fun _ => Nat.le_succ _, Nat.le_succ _⟩
  | some q =>
      let a := M.tr q none (fun j => (c.2.1 j).head)
      change (∀ j, ((c.2.1 j).step (a.workTapes j)).spaceUsed ≤ (c.2.1 j).spaceUsed + 1) ∧
        (c.2.2 ++ a.output.toList).length ≤ c.2.2.length + 1
      constructor
      · exact fun j => (c.2.1 j).spaceUsed_step_le (a.workTapes j)
      · rw [List.length_append]
        exact Nat.add_le_add_left (by cases a.output <;> simp) _

noncomputable def nativePreparedRunClocked (M : MultiTapeTM k Sym Q)
    (p : NativePreparedState k Sym Q × ℕ) : NativePreparedState k Sym Q :=
  (nativePreparedStep M)^[p.2] p.1

theorem nativePreparedRunClocked_polytime (M : MultiTapeTM k Sym Q) :
    ComputableInPolyTime (nativePreparedRunClocked M)
      (encPair nativePreparedEncoding encUnary) nativePreparedEncoding := by
  let encC := nativePreparedEncoding (k := k) (Sym := Sym) (Q := Q)
  let enc := encPair encC encUnary
  let size := fun n : ℕ =>
    2 * Nat.card (Option Q) + 2 * k * (8 * (Nat.card Sym + 2) * n + 1) +
      (2 * Nat.card Sym + 1) * n + 2
  have hsize : PolynomiallyBounded size := by unfold size; fun_prop
  let inv := fun (p : NativePreparedState k Sym Q × ℕ) i (c : NativePreparedState k Sym Q) =>
    (∀ j, (c.2.1 j).spaceUsed ≤ (p.1.2.1 j).spaceUsed + i) ∧
      c.2.2.length ≤ p.1.2.2.length + i
  refine (ComputableInPolyTime.iterate_spec
    (encIn := enc) (encState := encC) (step := nativePreparedStep M)
    (count := Prod.snd) (init := Prod.fst) (.snd _ _) (.fst _ _)
    (nativePreparedStep_polytime M) inv ?_ ?_
    (PolyBounded.of_polynomiallyBounded (fun p => (enc p).length) hsize) ?_).1
  · intro p
    exact ⟨fun j => Nat.le_refl _, Nat.le_refl _⟩
  · intro p i c _ hc
    have h := nativePreparedStep_growth M c
    exact ⟨fun j => (h.1 j).trans (Nat.add_le_add_right (hc.1 j) 1),
      h.2.trans (Nat.add_le_add_right hc.2 1)⟩
  · intro p i c hi hc
    have hep : (enc p).length = 2 * (encC p.1).length + 1 + p.2 := by
      simp only [enc, length_encPair, encUnary_apply, List.length_replicate]
    apply nativePreparedEncoding_le
    · intro j
      have h := nativePreparedTape_le p.1 j
      have hj := hc.1 j
      change (p.1.2.1 j).spaceUsed ≤ (encC p.1).length at h
      omega
    · have h := nativePreparedOutput_le p.1
      have ho := hc.2
      change p.1.2.2.length ≤ (encC p.1).length at h
      omega

end Papers.LowTotalDegree.Tuple
