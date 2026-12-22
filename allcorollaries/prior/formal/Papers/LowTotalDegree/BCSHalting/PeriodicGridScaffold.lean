module

public import Papers.LowTotalDegree.BCSHalting.PeriodicGridSignals
public import Papers.LowTotalDegree.BCSHalting.RobinsonPeriodDescent
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PeriodicGridSignals

open Cslib.WangTile.Robinson

/-- Local conditions for a seam-marked Robinson layer. Away from the seams,
edges still match. The seam flags must come from columns and rows; the Wang
encoding will enforce this by propagating each flag along its seam direction. -/
structure Scaffold (V H : ℤ → Prop) (E N : ℤ → ℤ → Prop) (f : ℤ → ℤ → Index) where
  crossV : Crossing V H E
  crossH : Crossing H V N
  horizontal : ∀ x y, ¬ V x → ¬ V (x + 1) → ¬ H y →
    (tile (components (f x y))).right = (tile (components (f (x + 1) y))).left
  vertical : ∀ x y, ¬ V x → ¬ H y → ¬ H (y + 1) →
    (tile (components (f x y))).top = (tile (components (f x (y + 1)))).bottom

/-- A periodic scaffold must have both kinds of seams. Otherwise the
crossing signals force the scaffold to be an unmodified periodic Robinson
plane, contrary to period descent. -/
theorem Scaffold.seams {V H : ℤ → Prop} {E N : ℤ → ℤ → Prop} {f : ℤ → ℤ → Index}
    (S : Scaffold V H E N f) (m n : ℕ)
    (vperiod : ∀ x, V x → V (x + (m + 1 : ℕ)))
    (hperiod : ∀ y, H y → H (y + (n + 1 : ℕ)))
    (fperiod : Wang.HorizontalPeriod f (m + 1)) :
    (∃ x, V x) ∧ (∃ y, H y) := by
  have hvh := seam_presence_iff S.crossV S.crossH m n vperiod hperiod
  by_cases hv : ∃ x, V x
  · exact ⟨hv, hvh.mp hv⟩
  · have hh : ¬ ∃ y, H y := fun h => hv (hvh.mpr h)
    let P : IndexPlane :=
      ⟨f, fun x y => S.horizontal x y (fun h => hv ⟨x, h⟩) (fun h => hv ⟨x + 1, h⟩)
        (fun h => hh ⟨y, h⟩),
        fun x y => S.vertical x y (fun h => hv ⟨x, h⟩) (fun h => hh ⟨y, h⟩)
          (fun h => hh ⟨y + 1, h⟩)⟩
    exact (Robinson.no_horizontal_period P (m + 1) (Nat.succ_pos m) fperiod).elim

/-- There is a nearest strictly later seam in a periodic direction. -/
theorem next_seam {V : ℤ → Prop} (x : ℤ) (m : ℕ) (hx : V x)
    (vm : ∀ x, V x → V (x + (m + 1 : ℕ))) :
    ∃ k : ℕ, V (x + (k + 1 : ℕ)) ∧ ∀ i : ℕ, i < k → ¬ V (x + (i + 1 : ℕ)) := by
  classical
  have hex : ∃ k : ℕ, V (x + (k + 1 : ℕ)) := ⟨m, vm x hx⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩

/-- A maximal nonempty interval between two consecutive seams. -/
structure OpenStrip (V : ℤ → Prop) where
  lo : ℤ
  hi : ℤ
  nonempty : lo ≤ hi
  left_seam : V (lo - 1)
  right_seam : V (hi + 1)
  interior : ∀ i, lo ≤ i → i ≤ hi → ¬ V i

theorem openStrip_of_seam {V : ℤ → Prop} (x : ℤ) (m : ℕ) (hx : V x)
    (vm : ∀ x, V x → V (x + (m + 1 : ℕ)))
    (sep : ∀ x, V x → ¬ V (x + 1)) : Nonempty (OpenStrip V) := by
  obtain ⟨k, hk, hnone⟩ := next_seam x m hx vm
  have hpos : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    subst k
    exact sep x hx (by simpa using hk)
  have hspan : x + 1 ≤ x + (k : ℤ) := by omega
  refine ⟨⟨x + 1, x + k, hspan, ?_, ?_, ?_⟩⟩
  · simpa using hx
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hk
  · intro i hi hj
    let j := (i - x - 1).toNat
    have hj' : (j : ℤ) = i - x - 1 := Int.toNat_of_nonneg (by omega)
    have hlt : j < k := by omega
    have eq : x + (j + 1 : ℕ) = i := by
      rw [Nat.cast_add, Nat.cast_one, hj']
      omega
    exact eq ▸ hnone j hlt

/-- Independent seam intervals suffice; a negative-case witness need not
be a square. -/
theorem Scaffold.rectangle {V H : ℤ → Prop} {E N : ℤ → ℤ → Prop} {f : ℤ → ℤ → Index}
    (S : Scaffold V H E N f) (m n : ℕ)
    (vm : ∀ x, V x → V (x + (m + 1 : ℕ)))
    (hn : ∀ y, H y → H (y + (n + 1 : ℕ)))
    (hp : Wang.HorizontalPeriod f (m + 1))
    (vsep : ∀ x, V x → ¬ V (x + 1)) (hsep : ∀ y, H y → ¬ H (y + 1)) :
    Nonempty (OpenStrip V × OpenStrip H) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := S.seams m n vm hn hp
  obtain ⟨v⟩ := openStrip_of_seam x m hx vm vsep
  obtain ⟨h⟩ := openStrip_of_seam y n hy hn hsep
  exact ⟨v, h⟩

end Papers.LowTotalDegree.BCSHalting.PeriodicGridSignals
