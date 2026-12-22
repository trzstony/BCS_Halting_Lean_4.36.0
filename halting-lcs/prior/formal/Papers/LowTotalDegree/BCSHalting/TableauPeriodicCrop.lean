module

public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicRules

/-! A periodic local - rule plane contains horizontal and vertical seams.
Crop between consecutive seams and recover the genuine accepting TM0
rectangle, including the complete initialized input. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauPeriodicCrop

open Turing TableauTM0 TableauPeriodicRules PeriodicGridSignals

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  {M : TM0.Machine Γ Λ} {input : List Γ} {s : ℤ → ℤ → Site Γ Λ input.length}

theorem constant_of_adjacent {A : Type} (f : ℤ → A) (h : ∀ i, f i = f (i + 1)) (i : ℤ) :
    f i = f 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (h i).symm.trans ih
  | pred i ih =>
    have hh := h (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by omega] at hh
    exact hh.trans ih

def V (s : ℤ → ℤ → Site Γ Λ input.length) (x : ℤ) : Prop := (s x 0).v = true
def H (s : ℤ → ℤ → Site Γ Λ input.length) (y : ℤ) : Prop := (s 0 y).h = true

theorem v_eq (hs : ∀ x y, At M input s x y) (x y : ℤ) :
    (s x y).v = (s x 0).v :=
  constant_of_adjacent (fun j => (s x j).v) (fun j => (hs x j).1) y

theorem h_eq (hs : ∀ x y, At M input s x y) (x y : ℤ) :
    (s x y).h = (s 0 y).h :=
  constant_of_adjacent (fun i => (s i y).h) (fun i => (hs i y).2.1) x

theorem v_true (hs : ∀ x y, At M input s x y) (x y : ℤ) :
    (s x y).v = true ↔ V s x := by rw [v_eq hs]; rfl

theorem h_true (hs : ∀ x y, At M input s x y) (x y : ℤ) :
    (s x y).h = true ↔ H s y := by rw [h_eq hs]; rfl

theorem v_false (hs : ∀ x y, At M input s x y) (x y : ℤ) :
    (s x y).v = false ↔ ¬ V s x := by
  rw [← v_true hs x y]
  cases (s x y).v <;> decide

theorem h_false (hs : ∀ x y, At M input s x y) (x y : ℤ) :
    (s x y).h = false ↔ ¬ H s y := by
  rw [← h_true hs x y]
  cases (s x y).h <;> decide

theorem scaffold (hs : ∀ x y, At M input s x y) :
    Scaffold (V s) (H s) (fun x y => (s x y).east = true)
      (fun y x => (s x y).north = true) (fun x y => (s x y).index) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hv hh
    obtain ⟨_, _, _, _, he, _⟩ := hs x y
    exact he ((v_true hs x y).mpr hv) ((h_false hs x y).mpr hh)
  · intro x y he hh
    obtain ⟨_, _, _, _, _, hhE, _⟩ := hs x y
    obtain ⟨hv, hE⟩ := hhE he ((h_false hs x y).mpr hh)
    exact ⟨(v_false hs x y).mp hv, hE⟩
  · intro y x hh hv
    obtain ⟨_, _, _, _, _, _, hn, _⟩ := hs x y
    exact hn ((h_true hs x y).mpr hh) ((v_false hs x y).mpr hv)
  · intro y x hn hv
    obtain ⟨_, _, _, _, _, _, _, hhn, _⟩ := hs x y
    obtain ⟨hh, hN⟩ := hhn hn ((v_false hs x y).mpr hv)
    exact ⟨(h_false hs x y).mp hh, hN⟩
  · intro x y hv hnext hh
    obtain ⟨_, _, _, _, _, _, _, _, hhor, _⟩ := hs x y
    exact hhor ((v_false hs x y).mpr hv) ((v_false hs (x + 1) y).mpr hnext)
      ((h_false hs x y).mpr hh)
  · intro x y hv hh hnext
    obtain ⟨_, _, _, _, _, _, _, _, _, hvert, _⟩ := hs x y
    exact hvert ((v_false hs x y).mpr hv) ((h_false hs x y).mpr hh)
      ((h_false hs x (y + 1)).mpr hnext)

theorem seams_separated (hs : ∀ x y, At M input s x y) :
    (∀ x, V s x → ¬ V s (x + 1)) ∧ (∀ y, H s y → ¬ H s (y + 1)) := by
  constructor
  · intro x hx
    obtain ⟨_, _, he, _⟩ := hs x 0
    exact (v_false hs (x + 1) 0).mp (he hx)
  · intro y hy
    obtain ⟨_, _, _, he, _⟩ := hs 0 y
    exact (h_false hs 0 (y + 1)).mp (he hy)

theorem strips (hs : ∀ x y, At M input s x y)
    (m n : ℕ) (hmp : ∀ x y, s (x + (m + 1 : ℕ)) y = s x y)
    (hnp : ∀ x y, s x (y + (n + 1 : ℕ)) = s x y) :
    Nonempty (OpenStrip (V s) × OpenStrip (H s)) := by
  obtain ⟨hv, hh⟩ := seams_separated hs
  apply (scaffold hs).rectangle m n ?_ ?_ ?_ hv hh
  · intro x hx
    unfold V at hx ⊢
    rwa [hmp]
  · intro y hy
    unfold H at hy ⊢
    rwa [hnp]
  · intro x y
    exact congrArg Site.index (hmp x y)

theorem bottom_strip (hs : ∀ x y, At M input s x y)
    (v : OpenStrip (V s)) (h : OpenStrip (H s)) :
    ∃ origin, (v.lo ≤ origin ∧ origin ≤ v.hi) ∧ ∀ i, v.lo ≤ i → i ≤ v.hi →
      (s i h.lo).cell = encodeCell (TM0.init input) origin i := by
  let w := (v.hi - v.lo + 1).toNat
  have hw : (w : ℤ) = v.hi - v.lo + 1 := Int.toNat_of_nonneg (by have := v.nonempty; omega)
  have hy : h.lo - 1 + 1 = h.lo := by omega
  have scan (x : ℤ) (hxl : v.lo ≤ x) (hxr : x ≤ v.hi) :
      ((s (x - 1) h.lo).v = true → (s x h.lo).phase = none) ∧
        TableauBottomScan.step default default input (s x h.lo).phase (s x h.lo).cell =
          some (s (x + 1) h.lo).phase ∧
        ((s (x + 1) h.lo).v = true → (s (x + 1) h.lo).phase = some (Fin.last input.length)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hscan⟩ := hs x (h.lo - 1)
    rw [hy] at hscan
    exact hscan ((h_true hs x (h.lo - 1)).mpr h.left_seam)
      ((v_false hs x h.lo).mpr (v.interior x hxl hxr))
  apply TableauBottomTM0.decode_strip input v.lo v.hi v.nonempty
    (fun x => (s x h.lo).cell) (fun j => (s (v.lo + j) h.lo).phase)
  · simpa only [Nat.cast_zero, add_zero] using
      (scan v.lo le_rfl v.nonempty).1 ((v_true hs (v.lo - 1) h.lo).mpr v.left_seam)
  · change (s (v.lo + (w : ℤ)) h.lo).phase = some (Fin.last input.length)
    rw [show v.lo + (w : ℤ) = v.hi + 1 by omega]
    exact (scan v.hi v.nonempty le_rfl).2.2 ((v_true hs (v.hi + 1) h.lo).mpr v.right_seam)
  · intro j hj
    have hj' : j < w := hj
    have he := (scan (v.lo + j) (by omega) (by omega)).2.1
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using he

theorem crop (hs : ∀ x y, At M input s x y)
    (v : OpenStrip (V s)) (h : OpenStrip (H s)) :
    ∃ origin, LegalRectangle M input origin v.lo v.hi (h.hi - h.lo).toNat
      (fun t i => (s i (h.lo + t)).cell) := by
  obtain ⟨o, ho, hbase⟩ := bottom_strip hs v h
  let tmax := (h.hi - h.lo).toNat
  have htmax : (tmax : ℤ) = h.hi - h.lo :=
    Int.toNat_of_nonneg (by have := h.nonempty; omega)
  refine ⟨o, ⟨ho, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Nat.cast_zero, add_zero] using hbase
  · intro t ht i hil hir
    have ht' : t < tmax := ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs', _⟩ := hs i (h.lo + t)
    have hp := hs' ((v_false hs i _).mpr (v.interior i hil hir))
      ((h_false hs i _).mpr (h.interior _ (by omega) (by omega)))
      ((h_false hs i _).mpr (h.interior _ (by omega) (by omega)))
    have hL : (s (i - 1) (h.lo + t)).v = decide (i = v.lo) := by
      by_cases hi : i = v.lo
      · subst i
        rw [decide_eq_true rfl]
        exact (v_true hs _ _).mpr v.left_seam
      · rw [decide_eq_false hi]
        exact (v_false hs _ _).mpr (v.interior _ (by omega) (by omega))
    have hR : (s (i + 1) (h.lo + t)).v = decide (i = v.hi) := by
      by_cases hi : i = v.hi
      · subst i
        rw [decide_eq_true rfl]
        exact (v_true hs _ _).mpr v.right_seam
      · rw [decide_eq_false hi]
        exact (v_false hs _ _).mpr (v.interior _ (by omega) (by omega))
    rw [hL, hR] at hp
    exact hp.1
  · intro t ht i hil hir
    have ht' : t < tmax := ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs', _⟩ := hs i (h.lo + t)
    have hp := hs' ((v_false hs i _).mpr (v.interior i hil hir))
      ((h_false hs i _).mpr (h.interior _ (by omega) (by omega)))
      ((h_false hs i _).mpr (h.interior _ (by omega) (by omega)))
    have hL : (s (i - 1) (h.lo + t)).v = decide (i = v.lo) := by
      by_cases hi : i = v.lo
      · subst i
        rw [decide_eq_true rfl]
        exact (v_true hs _ _).mpr v.left_seam
      · rw [decide_eq_false hi]
        exact (v_false hs _ _).mpr (v.interior _ (by omega) (by omega))
    have hR : (s (i + 1) (h.lo + t)).v = decide (i = v.hi) := by
      by_cases hi : i = v.hi
      · subst i
        rw [decide_eq_true rfl]
        exact (v_true hs _ _).mpr v.right_seam
      · rw [decide_eq_false hi]
        exact (v_false hs _ _).mpr (v.interior _ (by omega) (by omega))
    rw [hL, hR] at hp
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hp.2
  · intro i hil hir
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htop, _⟩ := hs i h.hi
    have hh := htop ((v_false hs i _).mpr (v.interior i hil hir))
      ((h_false hs i _).mpr (h.interior _ h.nonempty le_rfl)) ((h_true hs i _).mpr h.right_seam)
    simpa only [show h.lo + ((h.hi - h.lo).toNat : ℤ) = h.hi by omega] using hh

/-- Every periodic plane of the executable local predicate gives a
genuine halt, with no assumed periodic compiler theorem. -/
theorem halts_of_periodic (hp : AxisPeriodic M input) : (TM0.eval M input).Dom := by
  obtain ⟨s, m, n, hm, hn, hmp, hnp, hs⟩ := hp
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v, h⟩ := strips hs m n hmp hnp
      obtain ⟨_, R⟩ := crop hs v h
      exact R.halts

end Papers.LowTotalDegree.BCSHalting.TableauPeriodicCrop
