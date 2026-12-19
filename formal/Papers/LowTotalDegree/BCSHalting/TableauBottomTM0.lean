module

public import Papers.LowTotalDegree.BCSHalting.TableauBottomScan
public import Papers.LowTotalDegree.BCSHalting.TableauRectangle
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauBottomTM0

open TableauRowScans TableauBottomScan TableauTM0 Turing
set_option linter.style.whitespace false

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- Translation of the exact Mathlib initialization to a chosen head column. -/
theorem init_cell (input : List Γ) (origin i : ℤ) :
    encodeCell (TM0.init (Λ := Λ) input) origin i =
      (if i < origin then default else input.getD (i-origin).toNat default,
        if i = origin then some default else none) := by
  apply Prod.ext
  · by_cases hi : i < origin
    · obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero (a := i-origin) (by omega)
      simpa only [encodeCell, Int.sub_zero, hn, hi, ite_true] using
        (init_symbol_negative (Λ := Λ) input n)
    · have he := Int.toNat_of_nonneg (a := i-origin) (by omega)
      simpa only [encodeCell, Int.sub_zero, he, hi, ite_false] using
        (init_symbol_nonnegative (Λ := Λ) input (i-origin).toNat)
  · rfl

variable [DecidableEq Γ] [DecidableEq Λ]

/-- Local initial-row annotations imply the exact bottom premise of
`LegalRectangle`, with an origin inside the rectangle. -/
theorem decode_strip (input : List Γ) (lo hi : ℤ) (hle : lo ≤ hi)
    (cells : ℤ → Cell Γ Λ) (phases : ℕ → Option (Fin (input.length + 1)))
    (hfirst : phases 0 = none) (hlast : phases (hi-lo+1).toNat = some (Fin.last input.length))
    (hstep : ∀ j < (hi-lo+1).toNat,
      step default default input (phases j) (cells (lo+j)) = some (phases (j+1))) :
    ∃ origin, (lo ≤ origin ∧ origin ≤ hi) ∧ ∀ i, lo ≤ i → i ≤ hi →
      cells i = encodeCell (TM0.init input) origin i := by
  let w := (hi-lo+1).toNat
  have hw : (w : ℤ) = hi-lo+1 := Int.toNat_of_nonneg (by omega)
  have ht := trace_of_edges (step default (default : Λ) input) w
    (fun j => cells (lo+j)) phases hstep
  rw [hfirst, hlast] at ht
  obtain ⟨k,hk,_,hrow⟩ := decode_row default (default : Λ) input w (fun j => cells (lo+j)) ht
  refine ⟨lo+k, ⟨by omega, by omega⟩, ?_⟩
  intro i hil hir
  let j := (i-lo).toNat
  have hj : (j : ℤ) = i-lo := Int.toNat_of_nonneg (by omega)
  have h := hrow j (by omega)
  have hcol : lo + (j : ℤ) = i := by omega
  have hlt : (j < k) = (i < lo+(k : ℤ)) := propext (by omega)
  have heq : (j = k) = (i = lo+(k : ℤ)) := propext (by omega)
  have hsub : j-k = (i-(lo+(k : ℤ))).toNat := by omega
  simp only [hcol, hlt, heq, hsub] at h
  rw [init_cell]
  exact h

/-- The actual initialization row has a valid local scan if the rectangle
contains the head and enough cells to its right for the entire input. -/
theorem encode_strip (input : List Γ) (lo hi origin : ℤ)
    (horigin : lo ≤ origin ∧ origin ≤ hi) (hfit : (input.length : ℤ) ≤ hi-origin+1) :
    ∃ phases : ℕ → Option (Fin (input.length + 1)), phases 0 = none ∧
      phases (hi-lo+1).toNat = some (Fin.last input.length) ∧
      ∀ j < (hi-lo+1).toNat, step default (default : Λ) input (phases j)
        (encodeCell (TM0.init input) origin (lo+j)) = some (phases (j+1)) := by
  let w := (hi-lo+1).toNat
  let k := (origin-lo).toNat
  have hw : (w : ℤ) = hi-lo+1 := Int.toNat_of_nonneg (by omega)
  have hk : (k : ℤ) = origin-lo := Int.toNat_of_nonneg (by omega)
  let cells (j : ℕ) := encodeCell (TM0.init (Λ := Λ) input) origin (lo+j)
  have ht := encode_row default (default : Λ) input w k (by omega) (by omega) cells (by
    intro i _
    have hlt : (i < k) = (lo+(i : ℤ) < origin) := propext (by omega)
    have heq : (i = k) = (lo+(i : ℤ) = origin) := propext (by omega)
    have hsub : i-k = (lo+(i : ℤ)-origin).toNat := by omega
    dsimp only [cells]
    rw [init_cell]
    simp only [hlt, heq, hsub])
  exact edges_of_trace (step default default input) w cells none _ ht

end Papers.LowTotalDegree.BCSHalting.TableauBottomTM0
