import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite rational-grid certificate for infeasibility of a continuous
nonnegative residual on a cube. Variables originally in [-1,1] can be
represented by 2t-1. This is a component of the bounded-dimension game
decision argument, not a real-closed-fields decision oracle. -/
set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility

open Set

def cube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc 0 1)

theorem cube_compact (d : ℕ) : IsCompact (cube d) := by
  convert isCompact_pi_infinite (s := fun _ : Fin d => Icc (0 : ℝ) 1)
    (fun _ => isCompact_Icc) using 1
  ext x
  simp [cube]
  change ((∀ i : Fin d, 0 ≤ x i) ∧ (∀ i : Fin d, x i ≤ 1)) ↔ _
  exact forall_and.symm

theorem cube_nonempty (d : ℕ) : (cube d).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  intro i _
  exact ⟨le_rfl, by norm_num⟩

noncomputable def realGrid {d n : ℕ} (v : Fin d → Fin (n+1)) : Fin d → ℝ :=
  fun i => (v i : ℕ) / (n : ℝ)

def ratGrid {d n : ℕ} (v : Fin d → Fin (n+1)) : Fin d → ℚ :=
  fun i => (v i : ℕ) / (n : ℚ)

theorem realGrid_mem {d n : ℕ} (v : Fin d → Fin (n+1)) (hn : 0 < n) :
    realGrid v ∈ cube d := by
  intro i _
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply (div_le_one (Nat.cast_pos.mpr hn)).2
    exact_mod_cast Nat.le_of_lt_succ (v i).isLt

theorem grid_covers {d n : ℕ} (hn : 0 < n) {x : Fin d → ℝ} (hx : x ∈ cube d) :
    ∃ v : Fin d → Fin (n+1), ∀ i, |x i - realGrid v i| ≤ 1 / (n : ℝ) := by
  have hcoord (i : Fin d) : x i ∈ Icc (0 : ℝ) 1 := hx i (mem_univ i)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfloor (i : Fin d) : ⌊(n : ℝ)*x i⌋₊ < n+1 := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_of_le (by nlinarith [(hcoord i).2])
  refine ⟨fun i => ⟨_, hfloor i⟩, ?_⟩
  intro i
  have hf := Nat.floor_le (mul_nonneg hnR.le (hcoord i).1)
  have hl := Nat.lt_floor_add_one ((n : ℝ)*x i)
  have ha : 0 ≤ x i - (⌊(n : ℝ)*x i⌋₊ : ℝ) / (n : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm] using hf
  change |x i - (⌊(n : ℝ)*x i⌋₊ : ℝ) / (n : ℝ)| ≤ _
  rw [abs_of_nonneg ha]
  apply (le_div_iff₀ hnR).2
  have hcancel : (⌊(n : ℝ)*x i⌋₊ : ℝ) / n * n = (⌊(n : ℝ)*x i⌋₊ : ℝ) :=
    div_mul_cancel₀ _ hnR.ne'
  rw [sub_mul, hcancel]
  linarith

theorem cast_ratGrid {d n : ℕ} (v : Fin d → Fin (n+1)) (i : Fin d) :
    ((ratGrid v i : ℚ) : ℝ) = realGrid v i := by
  simp [ratGrid, realGrid]

/-- Given a certified Lipschitz upper bound on the residual, exact
feasibility is equivalent to passing every finite rational-grid check.
Infeasibility is witnessed by one finite grid. -/
theorem feasibility_iff_all_grids {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (L : ℚ) (hL : 0 ≤ L) (hf : Continuous f)
    (hnonneg : ∀ x ∈ cube d, 0 ≤ f x)
    (hlip : ∀ x ∈ cube d, ∀ y ∈ cube d, ∀ ε : ℝ, 0 ≤ ε →
      (∀ i, |x i - y i| ≤ ε) → |f x - f y| ≤ (L : ℝ)*ε) :
    (∃ x ∈ cube d, f x = 0) ↔
      ∀ n : ℕ, 0 < n → ∃ v : Fin d → Fin (n+1),
        f (realGrid v) ≤ (L : ℝ) / n := by
  constructor
  · rintro ⟨x, hx, hfx⟩ n hn
    obtain ⟨v,hv⟩ := grid_covers hn hx
    refine ⟨v, ?_⟩
    have hc := realGrid_mem v hn
    have h := hlip x hx _ hc (1 / (n : ℝ)) (by positivity) hv
    rw [hfx, zero_sub, abs_neg, abs_of_nonneg (hnonneg _ hc)] at h
    simpa [div_eq_mul_inv] using h
  · intro h
    obtain ⟨x,hx,hmin⟩ := (cube_compact d).exists_isMinOn (cube_nonempty d) hf.continuousOn
    refine ⟨x,hx, le_antisymm ?_ (hnonneg x hx)⟩
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((L : ℝ) / f x + 1)
    have hnn : 0 < n := by
      have hR : 0 ≤ (L : ℝ) := Rat.cast_nonneg.mpr hL
      have hn' : (0 : ℝ) < n := by linarith [div_nonneg hR hpos.le]
      exact_mod_cast hn'
    obtain ⟨v,hv⟩ := h n hnn
    have hmin' : f x ≤ f (realGrid v) := hmin (realGrid_mem v hnn)
    have hlt : (L : ℝ) / n < f x := by
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnn
      apply (div_lt_iff₀ hn').2
      have hl := (div_lt_iff₀ hpos).1 (show (L : ℝ) / f x < n by linarith)
      simpa [mul_comm] using hl
    exact (not_lt_of_ge (hmin'.trans hv)) hlt

end HaltingLCS.NativeGridFeasibility
#print axioms HaltingLCS.NativeGridFeasibility.feasibility_iff_all_grids
