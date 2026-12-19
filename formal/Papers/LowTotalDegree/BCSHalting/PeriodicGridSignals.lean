module

public import Papers.LowTotalDegree.BCSHalting.PeriodicWang
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PeriodicGridSignals

/-- A diagonal signal is emitted by an A-seam unless it is already on a
B-seam. It propagates until a B-seam and cannot encounter a second A-seam
before being absorbed. This is a local rule on a square and its diagonal. -/
def Crossing (A B : ℤ → Prop) (signal : ℤ → ℤ → Prop) : Prop :=
  (∀ x y, A x → ¬ B y → signal (x+1) (y+1)) ∧
  (∀ x y, signal x y → ¬ B y → ¬ A x ∧ signal (x+1) (y+1))

/-- A single family of parallel seams cannot repeat without the cross-seams. -/
theorem crossing_forces_cross_seam {A B : ℤ → Prop} {signal : ℤ → ℤ → Prop}
    (rules : Crossing A B signal) (x : ℤ) (m : ℕ) (ha : A x)
    (hm : A (x + (m + 1 : ℕ))) : ∃ y, B y := by
  by_contra! hb
  have step (k : ℕ) : signal (x+1+k) (0+1+k) := by
    induction k with
    | zero => simpa using rules.1 x 0 ha (hb 0)
    | succ k hk =>
      have h := (rules.2 _ _ hk (hb _)).2
      simpa only [Nat.cast_succ, add_assoc] using h
  have hnot := (rules.2 _ _ (step m) (hb _)).1
  exact hnot (by simpa only [Nat.cast_succ, add_assoc, add_comm, add_left_comm] using hm)

/-- On a torus, the two crossing rules eliminate tilings with seams in
only one direction. This does not assert the existence of a seam. -/
theorem seam_presence_iff {vertical horizontal : ℤ → Prop}
    {east north : ℤ → ℤ → Prop} (eastRules : Crossing vertical horizontal east)
    (northRules : Crossing horizontal vertical north)
    (m n : ℕ)
    (vm : ∀ x, vertical x → vertical (x + (m + 1 : ℕ)))
    (hn : ∀ y, horizontal y → horizontal (y + (n + 1 : ℕ))) :
    (∃ x, vertical x) ↔ ∃ y, horizontal y := by
  constructor
  · rintro ⟨x, hx⟩
    exact crossing_forces_cross_seam eastRules x m hx (vm x hx)
  · rintro ⟨y, hy⟩
    exact crossing_forces_cross_seam northRules y n hy (hn y hy)

/-- On aligned square grids, the crossing signals have a concrete periodic
assignment: compare the last seam in the two coordinates modulo the side. -/
def squareSignal (n x y : ℤ) : Prop :=
  0 < x % n ∧ (y % n = 0 ∨ x % n < y % n)

private theorem next_residue {n x : ℤ} (hn : 0 < n) :
    (x+1) % n = if x % n + 1 < n then x % n + 1 else 0 := by
  have h0 := Int.emod_nonneg x hn.ne'
  have h1 := Int.emod_lt_of_pos x hn
  rw [← Int.emod_add_emod]
  split <;> rename_i h
  · exact Int.emod_eq_of_lt (by omega) h
  · rw [show x % n + 1 = n by omega, Int.emod_self]

theorem squareSignal_crossing (n : ℤ) (hn : 2 ≤ n) :
    Crossing (fun x => x % n = 0) (fun y => y % n = 0) (squareSignal n) := by
  have hp : 0 < n := by omega
  constructor
  · intro x y hx hy
    change x % n = 0 at hx
    change y % n ≠ 0 at hy
    have hy0 := Int.emod_nonneg y hp.ne'
    unfold squareSignal
    rw [next_residue hp, next_residue hp, hx]
    norm_num only [zero_add, zero_lt_one, true_and]
    rw [ite_eq_left (by omega)]
    split <;> omega
  · intro x y h hy
    change y % n ≠ 0 at hy
    obtain ⟨hx, hxy⟩ := h
    have hc := hxy.resolve_left hy
    have hlt := Int.emod_lt_of_pos y hp
    refine ⟨ne_of_gt hx, ?_⟩
    unfold squareSignal
    rw [next_residue hp, next_residue hp, ite_eq_left (by omega : x % n + 1 < n)]
    split <;> omega

theorem squareSignal_period_x (n x y : ℤ) :
    squareSignal n (x+n) y ↔ squareSignal n x y := by
  simp [squareSignal]

theorem squareSignal_period_y (n x y : ℤ) :
    squareSignal n x (y+n) ↔ squareSignal n x y := by
  simp [squareSignal]

end Papers.LowTotalDegree.BCSHalting.PeriodicGridSignals
