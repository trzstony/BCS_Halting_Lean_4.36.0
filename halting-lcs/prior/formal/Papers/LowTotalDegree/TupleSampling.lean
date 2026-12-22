module

public import Papers.LowTotalDegree.DiagonalSampling
import Mathlib.Tactic

/-! The full raw direction label is retained. Averaging over directions conditional on
the geometric line does not expose the checked point. This handles the first-coordinate
slice of the simultaneous test and the line branch of the five-prediction verifier. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd DiagonalSampling

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

local notation "Pt" => (Fin m → F)
local notation "NonzeroDirs" => (univ.erase (0 : Pt))
local notation "Lines" => (lines : Finset (Finset Pt))

omit [Fintype F] [DecidableEq F] in
/-- The manuscript's masked suffix; the separate raw direction tag is not changed. -/
def suffixDirection (j : Fin m) (raw : Pt) : Pt :=
  fun i => if i < j then 0 else raw i

omit [Fintype F] [DecidableEq F] in
@[simp] theorem suffixDirection_first (hm : 0 < m) (v : Pt) :
    suffixDirection ⟨0, hm⟩ v = v := by
  funext i
  have hi : ¬ i < (⟨0, hm⟩ : Fin m) := Nat.not_lt_zero _
  rw [suffixDirection, ite_eq_right hi]

/-- All raw nonzero directions that can describe this line. -/
def lineDirs (s : Finset Pt) : Finset Pt :=
  (NonzeroDirs).filter fun v => ∃ x ∈ s, line x v = s

theorem lineDirs_fiber {s : Finset Pt} {x : Pt} (hx : x ∈ s) :
    lineDirs s = (NonzeroDirs).filter (fun v => line x v = s) := by
  ext v
  simp only [lineDirs, mem_filter]
  constructor
  · rintro ⟨hv, y, _, hy⟩
    exact ⟨hv, (line_eq_of_mem (hy.symm ▸ hx : x ∈ line y v)).trans hy⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, x, hx, h⟩

theorem lineDirs_card {s : Finset Pt} (hs : s ∈ Lines) :
    (lineDirs s).card = Fintype.card F - 1 := by
  obtain ⟨a, v, _, rfl⟩ := mem_lines.mp hs
  rw [lineDirs_fiber (mem_line_base a v), nonzero_fiber_card a hs, ite_eq_left (mem_line_base a v)]

/-- Joint law of the geometric line, underlying raw direction, and checked point,
conditioned on a nonzero raw direction. The direction can be averaged at the line,
before the checked point is known. -/
theorem topAvg_labeled (hm : 0 < m) (f : Finset Pt → Pt → Pt → ℝ) :
    avg univ (fun x : Pt => avg NonzeroDirs (fun v => f (line x v) v x)) =
      uniformLineAvg (fun s x => avg (lineDirs s) (fun v => f s v x)) := by
  classical
  rw [← topAvg_eq_uniformLineAvg hm]
  simp only [avg]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  congr 1
  have htags (v : Pt) (hv : v ∈ NonzeroDirs) : line x v ∈ Lines :=
    mem_lines.mpr ⟨x, v, ne_of_mem_erase hv, rfl⟩
  rw [← sum_fiberwise_of_maps_to htags (fun v => f (line x v) v x),
    ← sum_fiberwise_of_maps_to htags
      (fun v => (∑ v' ∈ lineDirs (line x v), f (line x v) v' x) / (lineDirs (line x v)).card)]
  refine sum_congr rfl fun s hs => ?_
  by_cases hx : x ∈ s
  · rw [← lineDirs_fiber hx]
    have hs0 : ((lineDirs s).card : ℝ) ≠ 0 := by
      rw [lineDirs_card hs]
      exact Nat.cast_ne_zero.mpr (by have := two_le_card_F (F := F); omega)
    have e (v : Pt) (hv : v ∈ lineDirs s) : line x v = s := by
      rw [lineDirs_fiber hx] at hv
      exact (mem_filter.mp hv).2
    calc
      _ = ∑ v ∈ lineDirs s, f s v x := sum_congr rfl fun v hv => by rw [e v hv]
      _ = ∑ _v ∈ lineDirs s, (∑ v' ∈ lineDirs s, f s v' x) / (lineDirs s).card := by
        rw [sum_const, nsmul_eq_mul]
        field_simp
      _ = _ := sum_congr rfl fun v hv => by rw [e v hv]
  · have hEmpty : (NonzeroDirs).filter (fun v => line x v = s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hx ((mem_filter.mp hv).2 ▸ mem_line_base x v)
    simp [hEmpty]

/-- The (v=0) line branch does not run the comparison. Its exact omission factor
is (1-1/q^m); the remaining law averages the raw direction before the point. -/
theorem rawAvg_labeled (hm : 0 < m) (f : Finset Pt → Pt → Pt → ℝ) :
    avg univ (fun x : Pt => avg univ (fun v : Pt => if v = 0 then 0 else f (line x v) v x)) =
      (1 - ((Fintype.card F : ℝ) ^ m)⁻¹) *
        uniformLineAvg (fun s x => avg (lineDirs s) (fun v => f s v x)) := by
  rw [← topAvg_labeled hm, ← avg_scale]
  refine congrArg (avg (univ : Finset Pt)) (funext fun x => ?_)
  have hPt : (Fintype.card Pt : ℝ) = (Fintype.card F : ℝ) ^ m := by
    simp
  have hPt₂ : 2 ≤ Fintype.card Pt := by
    have hF := two_le_card_F (F := F)
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.pow_one 2]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
      (Nat.pow_le_pow_left hF m)
  have hU : (Fintype.card Pt : ℝ) ≠ 0 := by positivity
  have hN : ((NonzeroDirs).card : ℝ) ≠ 0 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    exact Nat.cast_ne_zero.mpr (by omega)
  unfold avg
  rw [← hPt, ← sum_erase_add _ _ (mem_univ (0 : Pt))]
  simp only [ite_true, add_zero, card_univ]
  have hs : (∑ v ∈ NonzeroDirs, if v = 0 then 0 else f (line x v) v x) =
      ∑ v ∈ NonzeroDirs, f (line x v) v x :=
    sum_congr rfl fun _ hv => ite_eq_right (ne_of_mem_erase hv)
  rw [hs]
  have he : ((NonzeroDirs).card : ℝ) = (Fintype.card Pt : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]
    norm_num
  rw [he] at hN ⊢
  field_simp

omit [DecidableEq F] in
/-- Either occurrence of the nonzero-direction slice retains at least half its mass. -/
theorem raw_nonzero_mass_ge_half (hm : 0 < m) :
    (1 : ℝ) / 2 ≤ 1 - ((Fintype.card F : ℝ) ^ m)⁻¹ := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast two_le_card_F (F := F)
  have hpow : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by
    calc
      (2 : ℝ) ≤ Fintype.card F := hq
      _ = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by linarith
  rw [inv_eq_one_div]
  linarith [show 1 / (Fintype.card F : ℝ) ^ m ≤ 1 / 2 from
    (div_le_iff₀ hpos).mpr (by linarith)]

end Papers.LowTotalDegree.Tuple
