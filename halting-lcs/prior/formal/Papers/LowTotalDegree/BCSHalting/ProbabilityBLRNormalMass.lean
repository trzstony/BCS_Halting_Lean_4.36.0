module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitLaw
import Mathlib.Tactic

/-! Hamming completeness from countable Boolean joins and normal faithful mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRNormalMass

open Filter Set Finset
open ProbabilityBLRAbstractOrbitLaw
open scoped ENNReal Topology symmDiff

variable {B : Type*} [BooleanAlgebra B]

/-- Normality is preservation of increasing countable joins. The complete
Hamming metric is proved below, rather than assumed in the interface. -/
structure NormalMass (B : Type*) [BooleanAlgebra B] extends Mass B where
  faithful : ∀ a, value a = 0 → a = ⊥
  normal : ∀ (f : ℕ → B) (a : B), Monotone f → IsLUB (Set.range f) a →
    Tendsto (fun n => (value (f n)).toReal) atTop (𝓝 (value a).toReal)

variable (m : NormalMass B)

def massR (a : B) : ℝ := (m.value a).toReal

theorem value_mono : Monotone m.value := by
  intro a b h
  have he : a ⊔ (b \ a) = b := by
    calc
      a ⊔ (b \ a) = b ⊓ a ⊔ (b \ a) := by rw [inf_eq_right.mpr h]
      _ = b := sup_inf_sdiff b a
  calc
    m.value a ≤ m.value a + m.value (b \ a) := le_self_add
    _ = m.value b := (m.add disjoint_sdiff_self_right).symm.trans (congrArg m.value he)

theorem value_ne_top (a : B) : m.value a ≠ ⊤ := by
  have ha := value_mono m (le_top (a := a))
  rw [m.top] at ha
  exact ne_top_of_le_ne_top ENNReal.one_ne_top ha

theorem massR_mono : Monotone (massR m) := by
  intro a b h
  exact ENNReal.toReal_mono (value_ne_top m b) (value_mono m h)

theorem massR_nonneg (a : B) : 0 ≤ massR m a := ENNReal.toReal_nonneg

theorem massR_sup_le (a b : B) : massR m (a ⊔ b) ≤ massR m a + massR m b := by
  have he : a ⊔ b = a ⊔ (b \ a) := by rw [sup_comm a b, sup_comm a (b \ a), sdiff_sup_self]
  calc
    massR m (a ⊔ b) = massR m a + massR m (b \ a) := by
      simp only [massR, he, m.add disjoint_sdiff_self_right,
        ENNReal.toReal_add (value_ne_top m _) (value_ne_top m _)]
    _ ≤ _ := add_le_add_right (massR_mono m (show b \ a ≤ b from sdiff_le)) (massR m a)

@[instance_reducible]
def hammingMetric : MetricSpace B where
  dist a b := massR m (a ∆ b)
  dist_self a := by simp [massR, symmDiff_self, m.bot]
  dist_comm a b := by rw [symmDiff_comm]
  dist_triangle a b c :=
    (massR_mono m (symmDiff_triangle a b c)).trans (massR_sup_le m _ _)
  eq_of_dist_eq_zero := by
    intro a b h
    apply symmDiff_eq_bot.mp
    apply m.faithful
    change (m.value (a ∆ b)).toReal = 0 at h
    simpa [ENNReal.ofReal_toReal (value_ne_top m _)] using congrArg ENNReal.ofReal h

variable (supNat : (ℕ → B) → B) (hj : ∀ f, IsLUB (Set.range f) (supNat f))
include hj

theorem le_join (f : ℕ → B) (i : ℕ) : f i ≤ supNat f := (hj f).1 (mem_range_self i)

theorem join_le {f : ℕ → B} {a : B} (h : ∀ i, f i ≤ a) : supNat f ≤ a := by
  apply (hj f).2
  rintro _ ⟨i, rfl⟩
  exact h i

def partialJoin (f : ℕ → B) : ℕ → B
  | 0 => ⊥
  | n + 1 => partialJoin f n ⊔ f n

omit hj in
theorem partialJoin_mono (f : ℕ → B) : Monotone (partialJoin f) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem partialJoin_lub (f : ℕ → B) : IsLUB (Set.range (partialJoin f)) (supNat f) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact bot_le
    | succ n ih => exact sup_le ih (le_join supNat hj f n)
  · intro a ha
    exact join_le supNat hj fun n =>
      (le_sup_right : f n ≤ partialJoin f (n + 1)).trans (ha (mem_range_self (n + 1)))

omit hj in
theorem massR_partialJoin_le (f : ℕ → B) (n : ℕ) :
    massR m (partialJoin f n) ≤ ∑ i ∈ range n, massR m (f i) := by
  induction n with
  | zero => simp [partialJoin, massR, m.bot]
  | succ n ih =>
    rw [partialJoin, sum_range_succ]
    exact (massR_sup_le m _ _).trans (add_le_add_left ih _)

theorem massR_join_le (f : ℕ → B) (hs : Summable fun i => massR m (f i)) :
    massR m (supNat f) ≤ ∑' i, massR m (f i) := by
  apply le_of_tendsto_of_tendsto (m.normal _ _ (partialJoin_mono f) (partialJoin_lub supNat hj f))
    hs.hasSum.tendsto_sum_nat
  exact Eventually.of_forall (massR_partialJoin_le m f)

theorem complete_hamming :
    @CompleteSpace B (hammingMetric m).toUniformSpace := by
  let _ : MetricSpace B := hammingMetric m
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨f, hmono, hgeom⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / (2 : ℝ)) ^ n) (fun n => by positivity)
  have hs : Summable (fun i => dist (u (f (i + 1))) (u (f i))) :=
    .of_nonneg_of_le (fun _ => dist_nonneg)
      (fun i => (hgeom i _ (hmono.monotone (Nat.le_add_right i 1))).le)
      summable_geometric_two
  let a (k : ℕ) := u (f k)
  let e (k : ℕ) := a (k + 1) ∆ a k
  let E (k : ℕ) := supNat (fun j => e (j + k))
  have hdiff (k j : ℕ) : a (j + k) ∆ a k ≤ E k := by
    induction j with
    | zero => simp only [zero_add, symmDiff_self, bot_le]
    | succ j ih =>
      have ht := symmDiff_triangle (a (j + 1 + k)) (a (j + k)) (a k)
      have he : a (j + 1 + k) ∆ a (j + k) = e (j + k) := by
        simp only [e, Nat.succ_add]
      exact ht.trans (sup_le (he.symm ▸ le_join supNat hj (fun t => e (t + k)) j) ih)
  have hcmp {k l : ℕ} (hkl : k ≤ l) : a l ∆ a k ≤ E k := by
    have h := hdiff k (l - k)
    rwa [Nat.sub_add_cancel hkl] at h
  let L := supNat (fun k => a k \ E k)
  have hLower (k : ℕ) : a k \ E k ≤ L := le_join supNat hj (fun l => a l \ E l) k
  have hUpper (k : ℕ) : L ≤ a k ⊔ E k := by
    apply join_le supNat hj
    intro l
    rcases le_total l k with h | h
    · have hh := (symmDiff_le_iff.mp (hcmp h)).2
      apply le_trans _ (le_sup_left : a k ≤ a k ⊔ E k)
      exact (sdiff_le_iff).2 (by simpa [sup_comm] using hh)
    · exact sdiff_le.trans ((symmDiff_le_iff.mp (hcmp h)).1)
  have hbound (k : ℕ) : dist (a k) L ≤ massR m (E k) := by
    apply massR_mono m
    apply symmDiff_le _ (hUpper k)
    have ha : a k ≤ (a k \ E k) ⊔ E k := by
      rw [sdiff_sup_self]
      exact le_sup_left
    exact ha.trans (sup_le_sup_right (hLower k) _)
  have hsum : Summable (fun k => massR m (e k)) := hs
  have htail (k : ℕ) : massR m (E k) ≤ ∑' j, massR m (e (j + k)) :=
    massR_join_le m supNat hj _ ((summable_nat_add_iff k).2 hsum)
  refine ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hmono.tendsto_atTop ?_⟩
  change Tendsto a atTop (𝓝 L)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hbound k).trans (htail k))
    (tendsto_sum_nat_add (fun i => massR m (e i)))

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRNormalMass
