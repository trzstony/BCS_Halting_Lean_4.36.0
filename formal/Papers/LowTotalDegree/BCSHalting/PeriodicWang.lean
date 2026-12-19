module

public import Papers.LowTotalDegree.BCSHalting.WangTorus
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Wang

open WangTile

/-- The axis-period formulation used by the finite-ring witness. -/
def HasAxisPeriodicTiling (T : TileSet) : Prop :=
  ∃ (f : ℤ → ℤ → Fin T.length) (m n : ℕ), 0 < m ∧ 0 < n ∧
    (∀ x y, HMatches (T.get (f x y)) (T.get (f (x + 1) y))) ∧
    (∀ x y, VMatches (T.get (f x y)) (T.get (f x (y + 1)))) ∧
    (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
    (∀ x y, f x (y + (n : ℤ)) = f x y)

theorem fin_succ_val_cases (m : ℕ) (i : Fin (m + 1)) :
    (i + 1).val = if i.val + 1 < m + 1 then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one']
  rw [Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have he : i.val + 1 = m + 1 := by have := i.isLt; omega
    rw [he, Nat.mod_self]

/-- A plane tiling with positive axial periods restricts to a torus, including both seams. -/
theorem axis_periodic_to_torus {T : TileSet} (h : HasAxisPeriodicTiling T) :
    ∃ m n, torusTileableBool T m n = true := by
  obtain ⟨f, m, n, hm, hn, hH, hV, hx, hy⟩ := h
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨m, n, (torusTileableBool_eq_true T m n).2 ⟨fun i j => f i.val j.val, ?_⟩⟩
      intro i j
      constructor
      · change HMatches (T.get (f i.val j.val)) (T.get (f (i + 1).val j.val))
        rw [fin_succ_val_cases]
        split_ifs with hi
        · simpa only [Nat.cast_add, Nat.cast_one] using hH i.val j.val
        · have he : (i.val : ℤ) + 1 = (m + 1 : ℕ) := by have := i.isLt; omega
          have hk := hH i.val j.val
          rw [he, show ((m + 1 : ℕ) : ℤ) = 0 + ((m + 1 : ℕ) : ℤ) by simp, hx] at hk
          exact hk
      · change VMatches (T.get (f i.val j.val)) (T.get (f i.val (j + 1).val))
        rw [fin_succ_val_cases]
        split_ifs with hj
        · simpa only [Nat.cast_add, Nat.cast_one] using hV i.val j.val
        · have he : (j.val : ℤ) + 1 = (n + 1 : ℕ) := by have := j.isLt; omega
          have hk := hV i.val j.val
          rw [he, show ((n + 1 : ℕ) : ℤ) = 0 + ((n + 1 : ℕ) : ℤ) by simp, hy] at hk
          exact hk

noncomputable def torusCoord (m : ℕ) (x : ℤ) : Fin (m + 1) :=
  (ZMod.finEquiv (m + 1)).symm (x : ZMod (m + 1))

theorem torusCoord_succ (m : ℕ) (x : ℤ) : torusCoord m (x + 1) = torusCoord m x + 1 := by
  simp [torusCoord]

theorem torusCoord_period (m : ℕ) (x : ℤ) :
    torusCoord m (x + ((m + 1 : ℕ) : ℤ)) = torusCoord m x := by
  simp [torusCoord]

theorem torus_to_axis_periodic {T : TileSet} (m n : ℕ)
    (h : torusTileableBool T m n = true) : HasAxisPeriodicTiling T := by
  obtain ⟨f, hf⟩ := (torusTileableBool_eq_true T m n).1 h
  refine ⟨fun x y => f (torusCoord m x) (torusCoord n y), m + 1, n + 1,
    Nat.succ_pos _, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [torusCoord_succ]
    exact (hf _ _).1
  · intro x y
    simp only [torusCoord_succ]
    exact (hf _ _).2
  · intro x y
    simp only [torusCoord_period]
  · intro x y
    simp only [torusCoord_period]

theorem axis_periodic_iff_finite_torus (T : TileSet) :
    HasAxisPeriodicTiling T ↔ ∃ m n, torusTileableBool T m n = true :=
  ⟨axis_periodic_to_torus, fun ⟨m, n, h⟩ => torus_to_axis_periodic m n h⟩

/-- Period vectors of a plane label form an additive subgroup of the lattice. -/
def periodGroup {I : Type*} (f : ℤ → ℤ → I) : AddSubgroup (ℤ × ℤ) where
  carrier := {v | ∀ x y, f (x + v.1) (y + v.2) = f x y}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq x y
    change f (x + (p.1 + q.1)) (y + (p.2 + q.2)) = _
    rw [← add_assoc, ← add_assoc, hq, hp]
  neg_mem' := by
    intro p hp x y
    have h := hp (x - p.1) (y - p.2)
    rw [sub_add_cancel, sub_add_cancel] at h
    exact h.symm

/-- Two independent periods can be replaced by positive axis periods. -/
theorem axis_periods_of_independent {I : Type*} (f : ℤ → ℤ → I) (u v : ℤ × ℤ)
    (hu : u ∈ periodGroup f) (hv : v ∈ periodGroup f)
    (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  let G := periodGroup f
  let d := u.1 * v.2 - u.2 * v.1
  have hm : v.2 • u - u.2 • v ∈ G := G.sub_mem (G.zsmul_mem hu _) (G.zsmul_mem hv _)
  have hn : u.1 • v - v.1 • u ∈ G := G.sub_mem (G.zsmul_mem hv _) (G.zsmul_mem hu _)
  have hmx : v.2 • u - u.2 • v = (d, 0) := by
    ext <;> simp [d, zsmul_eq_mul] <;> ring
  have hny : u.1 • v - v.1 • u = (0, d) := by
    ext <;> simp [d, zsmul_eq_mul] <;> ring
  rw [hmx] at hm
  rw [hny] at hn
  have hp : ((d.natAbs : ℤ), 0) ∈ G ∧ (0, (d.natAbs : ℤ)) ∈ G := by
    rw [Int.natCast_natAbs]
    by_cases hd : 0 ≤ d
    · simpa only [abs_of_nonneg hd] using And.intro hm hn
    · have ha := G.neg_mem hm
      have hb := G.neg_mem hn
      simpa only [abs_of_neg (lt_of_not_ge hd), Prod.neg_mk, neg_zero] using And.intro ha hb
  change (∀ x y, f (x + (d.natAbs : ℤ)) (y + 0) = f x y) ∧
    (∀ x y, f (x + 0) (y + (d.natAbs : ℤ)) = f x y) at hp
  have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr hdet
  refine ⟨d.natAbs, d.natAbs, hdpos, hdpos, ?_, ?_⟩
  · intro x y
    have hh := hp.1 x y
    simpa only [add_zero] using hh
  · intro x y
    have hh := hp.2 x y
    simpa only [add_zero] using hh

/-- Periodicity in the manuscript: two periods with nonzero determinant. -/
def HasDoublyPeriodicTiling (T : TileSet) : Prop :=
  ∃ (f : ℤ → ℤ → Fin T.length) (u v : ℤ × ℤ),
    u ∈ periodGroup f ∧ v ∈ periodGroup f ∧ u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
    (∀ x y, HMatches (T.get (f x y)) (T.get (f (x + 1) y))) ∧
    (∀ x y, VMatches (T.get (f x y)) (T.get (f x (y + 1))))

theorem doubly_periodic_iff_finite_torus (T : TileSet) :
    HasDoublyPeriodicTiling T ↔ ∃ m n, torusTileableBool T m n = true := by
  rw [← axis_periodic_iff_finite_torus]
  constructor
  · rintro ⟨f, u, v, hu, hv, hd, h₁, h₂⟩
    obtain ⟨m, n, hm, hn, hx, hy⟩ := axis_periods_of_independent f u v hu hv hd
    exact ⟨f, m, n, hm, hn, h₁, h₂, hx, hy⟩
  · rintro ⟨f, m, n, hm, hn, h₁, h₂, hx, hy⟩
    refine ⟨f, (m, 0), (0, n), ?_, ?_, ?_, h₁, h₂⟩
    · change ∀ x y, f (x + m) (y + 0) = f x y
      simpa only [add_zero] using hx
    · change ∀ x y, f (x + 0) (y + n) = f x y
      simpa only [add_zero] using hy
    · change (m : ℤ) * n - 0 * 0 ≠ 0
      rw [zero_mul, sub_zero]
      exact mul_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')

end Papers.LowTotalDegree.BCSHalting.Wang
