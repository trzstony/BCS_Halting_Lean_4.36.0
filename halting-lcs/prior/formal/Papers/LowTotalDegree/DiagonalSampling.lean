module

public import Papers.LowTotalDegree.EndToEnd
import Mathlib.Tactic

/-! The exact prefix-direction sampling law and its uniform-line component. -/

@[expose] public section

namespace Papers.LowTotalDegree.DiagonalSampling

open Finset EndToEnd

/-- Average a real function on a finite set; the empty average is zero. -/
noncomputable def avg {A : Type*} (s : Finset A) (f : A → ℝ) : ℝ :=
  (∑ a ∈ s, f a) / s.card

lemma avg_mono {A : Type*} (s : Finset A) {f g : A → ℝ} (h : ∀ a ∈ s, f a ≤ g a) :
    avg s f ≤ avg s g := div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma avg_nonneg {A : Type*} (s : Finset A) {f : A → ℝ} (h : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ avg s f := div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

lemma avg_const {A : Type*} {s : Finset A} (hs : s.Nonempty) (a : ℝ) :
    avg s (fun _ => a) = a := by
  unfold avg
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hs.card_ne_zero)

lemma avg_add {A : Type*} (s : Finset A) (f g : A → ℝ) :
    avg s (fun a => f a + g a) = avg s f + avg s g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_scale {A : Type*} (s : Finset A) (k : ℝ) (f : A → ℝ) :
    avg s (fun a => k * f a) = k * avg s f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_swap {A B : Type*} (s : Finset A) (t : Finset B) (f : A → B → ℝ) :
    avg s (fun a => avg t (f a)) = avg t (fun b => avg s (fun a => f a b)) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]; ring

/-- Vectors supported in the first `i+1` coordinates. -/
def prefixDirs {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (i : Fin m) : Finset (Fin m → F) :=
  univ.filter fun v => ∀ j : Fin m, i < j → v j = 0

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Lines" => (lines : Finset (Finset Pt))

lemma prefixDirs_nonempty (i : Fin m) : (prefixDirs (F := F) i).Nonempty :=
  ⟨0, by simp [prefixDirs]⟩

/-- Prefix sampler: independently uniform `i`, uniform base point `x`, and a uniform direction
in the prefix span, with a singleton when the direction is zero. -/
noncomputable def diagAvg (f : Finset Pt → Pt → ℝ) : ℝ :=
  avg univ fun i : Fin m => avg univ fun x : Pt =>
    avg (prefixDirs i) fun v => f (line x v) x

lemma diagAvg_mono {f g : Finset Pt → Pt → ℝ} (h : ∀ S x, f S x ≤ g S x) :
    diagAvg f ≤ diagAvg g :=
  avg_mono _ fun _ _ => avg_mono _ fun _ _ => avg_mono _ fun _ _ => h _ _

lemma diagAvg_mono_sampled {f g : Finset Pt → Pt → ℝ}
    (h : ∀ x v : Pt, f (line x v) x ≤ g (line x v) x) : diagAvg f ≤ diagAvg g :=
  avg_mono _ fun _ _ => avg_mono _ fun _ _ => avg_mono _ fun _ _ => h _ _

lemma diagAvg_nonneg {f : Finset Pt → Pt → ℝ} (h : ∀ S x, 0 ≤ f S x) : 0 ≤ diagAvg f :=
  avg_nonneg _ fun _ _ => avg_nonneg _ fun _ _ => avg_nonneg _ fun _ _ => h _ _

lemma diagAvg_const (hm : 0 < m) (a : ℝ) :
    diagAvg (F := F) (m := m) (fun _ _ => a) = a := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [diagAvg, avg_const (prefixDirs_nonempty _), avg_const univ_nonempty]

lemma diagAvg_add (f g : Finset Pt → Pt → ℝ) :
    diagAvg (fun S x => f S x + g S x) = diagAvg f + diagAvg g := by
  simp only [diagAvg, avg_add]

lemma diagAvg_scale (a : ℝ) (f : Finset Pt → Pt → ℝ) :
    diagAvg (fun S x => a * f S x) = a * diagAvg f := by
  simp only [diagAvg, avg_scale]

lemma diagAvg_point (hm : 0 < m) (f : Pt → ℝ) : diagAvg (fun _ x => f x) = avg univ f := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [diagAvg, avg_const (prefixDirs_nonempty _), avg_const univ_nonempty]

lemma mem_line_base (x v : Pt) : x ∈ line x v := mem_line.mpr ⟨0, by simp⟩

lemma line_zero (x : Pt) : line x 0 = {x} := by
  ext y
  simp [mem_line, eq_comm]

/-- Changing the base point along a fixed direction does not change the sampled line. -/
lemma line_eq_of_mem {x y v : Pt} (hy : y ∈ line x v) : line y v = line x v := by
  obtain ⟨a, rfl⟩ := mem_line.mp hy
  ext z
  simp only [mem_line]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨a + b, by simp [add_smul, add_assoc]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b - a, by rw [add_assoc, ← add_smul]; congr 2; ring⟩

lemma line_fiber (x v : Pt) :
    (univ.filter fun y : Pt => line y v = line x v) = line x v := by
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h ▸ mem_line_base y v, line_eq_of_mem⟩

lemma line_fiber_of_sample {S : Finset Pt} {v x : Pt} (h : line x v = S) :
    (univ.filter fun y : Pt => line y v = S) = S := by
  rw [← h, line_fiber]

lemma nonzero_fiber_card (x : Pt) {S : Finset Pt} (hS : S ∈ Lines) :
    #((univ.erase (0 : Pt)).filter fun v => line x v = S) =
      if x ∈ S then Fintype.card F - 1 else 0 := by
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    have he : S.card = Fintype.card F := by
      obtain ⟨a, v, hv, rfl⟩ := mem_lines.mp hS
      exact card_line hv
    rw [← he, ← card_erase_of_mem hx]
    apply card_bij' (fun v _ => x + v) (fun y _ => y - x)
    · intro v hv
      obtain ⟨hv0, hline⟩ := mem_filter.mp hv
      rw [mem_erase]
      refine ⟨?_, ?_⟩
      · have := ne_of_mem_erase hv0
        simpa using this
      · rw [← hline]
        exact mem_line.mpr ⟨1, by simp⟩
    · intro y hy
      obtain ⟨hyx, hyS⟩ := mem_erase.mp hy
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨sub_ne_zero.mpr hyx, mem_univ _⟩, ?_⟩
      obtain ⟨a, v, hv, rfl⟩ := mem_lines.mp hS
      exact (line_eq hv hyx.symm hx hyS).symm
    · intro a _
      abel
    · intro b _
      abel
  · rw [ite_eq_right hx, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hx ((mem_filter.mp hv).2 ▸ mem_line_base x v)

lemma top_count (f : Finset Pt → Pt → ℝ) :
    ∑ x : Pt, ∑ v ∈ univ.erase (0 : Pt), f (line x v) x =
      ((Fintype.card F - 1 : ℕ) : ℝ) * ∑ S ∈ Lines, ∑ x ∈ S, f S x := by
  have hfib (x : Pt) :
      ∑ v ∈ univ.erase (0 : Pt), f (line x v) x =
        ∑ S ∈ Lines, if x ∈ S then ((Fintype.card F - 1 : ℕ) : ℝ) * f S x else 0 := by
    rw [← sum_fiberwise_of_maps_to (fun v hv => mem_lines.mpr ⟨x, v, ne_of_mem_erase hv, rfl⟩)
      (fun v => f (line x v) x)]
    refine sum_congr rfl fun S hS => ?_
    calc
      _ = ∑ _v ∈ (univ.erase (0 : Pt)).filter (fun v => line x v = S), f S x :=
        sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, nonzero_fiber_card x hS]
        split_ifs <;> simp
  simp only [hfib]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum, ← sum_filter]
  congr 1
  ext x
  simp

/-- Average for uniform affine lines, then a uniform point on the selected line. -/
noncomputable def uniformLineAvg (f : Finset Pt → Pt → ℝ) : ℝ :=
  ∑ S : Finset Pt, lineLaw S * avg S (f S)

/-- Uniform base points and uniform nonzero directions give exactly the uniform-line law. -/
theorem topAvg_eq_uniformLineAvg (hm : 0 < m) (f : Finset Pt → Pt → ℝ) :
    avg univ (fun x : Pt => avg (univ.erase (0 : Pt)) (fun v => f (line x v) x)) =
      uniformLineAvg f := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : (Lines).Nonempty := lines_nonempty hm
  have hq' : (((Fintype.card F - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr
    (by have := two_le_card_F (F := F); omega)
  have hline (S : Finset Pt) (hS : S ∈ Lines) : S.card = Fintype.card F := by
    obtain ⟨a,v,hv,rfl⟩ := mem_lines.mp hS
    exact card_line hv
  have hcard := top_count (F := F) (m := m) (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hcard
  have hr : (∑ S ∈ Lines, (S.card : ℝ)) = ((Lines).card : ℝ) * Fintype.card F := by
    rw [sum_congr rfl (fun S hS => congrArg Nat.cast (hline S hS)), sum_const, nsmul_eq_mul]
  rw [hr] at hcard
  have hu : uniformLineAvg f =
      (∑ S ∈ Lines, ∑ x ∈ S, f S x) / (((Lines).card : ℝ) * Fintype.card F) := by
    unfold uniformLineAvg lineLaw
    rw [← sum_subset (subset_univ Lines) (fun S _ hs => by simp [hs]), Finset.sum_div]
    exact sum_congr rfl fun S hs => by
      simp only [hs, ite_true, avg, hline S hs]
      ring
  rw [hu]
  simp only [avg, ← Finset.sum_div, card_univ, top_count]
  rw [div_div, mul_comm ((univ.erase (0 : Pt)).card : ℝ), hcard]
  exact mul_div_mul_left _ _ hq' 

def lastIndex (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

lemma prefixDirs_last (hm : 0 < m) : prefixDirs (F := F) (lastIndex hm) = univ := by
  ext v
  simp only [prefixDirs, mem_filter, mem_univ, true_and, iff_true]
  intro j hj
  have h : (j : ℕ) < m := j.isLt
  have hp : m - 1 < (j : ℕ) := hj
  omega

/-- Isolate the last level and discard only the zero direction. -/
theorem diagAvg_top_le (hm : 0 < m) (f : Finset Pt → Pt → ℝ) (hf : ∀ S x, 0 ≤ f S x) :
    ((univ.erase (0 : Pt)).card : ℝ) / Fintype.card Pt / m * uniformLineAvg f ≤ diagAvg f := by
  let top : Fin m := lastIndex hm
  let N : ℝ := Fintype.card Pt
  let a (i : Fin m) := avg univ (fun x : Pt => avg (prefixDirs i) (fun v => f (line x v) x))
  have htop : a top / (m : ℝ) ≤ avg univ a := by
    change a top / (m : ℝ) ≤ (∑ i, a i) / (univ : Finset (Fin m)).card
    have hc : ((univ : Finset (Fin m)).card : ℝ) = m := by simp
    rw [hc]
    exact div_le_div_of_nonneg_right
      (single_le_sum (f := a) (fun i _ =>
        avg_nonneg _ fun x _ => avg_nonneg _ fun v _ => hf _ _) (mem_univ top)) (Nat.cast_nonneg _)
  change _ ≤ avg univ a
  refine le_trans ?_ htop
  dsimp only [a]
  rw [show prefixDirs (F := F) top = univ from prefixDirs_last hm, ← topAvg_eq_uniformLineAvg hm]
  let t := (univ.erase (0 : Pt))
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htn : (t.card : ℝ) ≠ 0 := by
    have hN := (lineLaw_isPairLaw (F := F) (m := m) hm).two_le_card
    exact Nat.cast_ne_zero.mpr (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  change (t.card : ℝ) / N / m * avg univ (fun x : Pt => avg t (fun v => f (line x v) x)) ≤ _
  rw [show (t.card : ℝ) / N / m * avg univ (fun x : Pt => avg t (fun v => f (line x v) x)) =
      (avg univ fun x : Pt => (∑ v ∈ t, f (line x v) x) / N) / m by
    simp only [avg, ← Finset.sum_div, card_univ]
    change (t.card : ℝ) / N / m * ((∑ x : Pt, ∑ v ∈ t, f (line x v) x) / t.card / N) =
      ((∑ x : Pt, ∑ v ∈ t, f (line x v) x) / N / N) / m
    field_simp]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact avg_mono _ fun x _ => div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hf _ _)) (Nat.cast_nonneg _)

/-- For a fixed direction, one can resample a uniform point on the line without changing the
joint law of the base point and the line. This includes the zero direction. -/
lemma fixed_dir_reaverage (v : Pt) (f : Finset Pt → Pt → ℝ) :
    avg univ (fun x : Pt => f (line x v) x) =
      avg univ (fun x : Pt => avg (line x v) (f (line x v))) := by
  let T : Finset (Finset Pt) := univ.image fun x : Pt => line x v
  have hmap (x : Pt) (hx : x ∈ univ) : line x v ∈ T := mem_image_of_mem _ hx
  unfold avg
  congr 1
  rw [← sum_fiberwise_of_maps_to hmap (fun x : Pt => f (line x v) x)]
  rw [← sum_fiberwise_of_maps_to hmap
    (fun x : Pt => (∑ y ∈ line x v, f (line x v) y) / (line x v).card)]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨a, _, ha⟩ := mem_image.mp hS
  have hS' : S.Nonempty := ⟨a, ha ▸ mem_line_base a v⟩
  have hf := line_fiber_of_sample ha
  have hl {x : Pt} (hx : x ∈ univ.filter fun x : Pt => line x v = S) : line x v = S :=
    (mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ univ.filter (fun x : Pt => line x v = S), f S x :=
      sum_congr rfl fun x hx => by rw [hl hx]
    _ = ∑ x ∈ S, f S x := by rw [hf]
    _ = ∑ _x ∈ S, (∑ y ∈ S, f S y) / (S.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      have h0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS'.card_ne_zero
      exact (div_mul_cancel₀ _ h0).symm
    _ = ∑ _x ∈ univ.filter (fun x : Pt => line x v = S),
        (∑ y ∈ S, f S y) / (S.card : ℝ) :=
      congrArg (fun t => ∑ _x ∈ t, (∑ y ∈ S, f S y) / (S.card : ℝ)) hf.symm
    _ = _ := sum_congr rfl fun x hx => by rw [hl hx]

theorem diagAvg_reaverage (f : Finset Pt → Pt → ℝ) :
    diagAvg f = diagAvg (fun S _ => avg S (f S)) := by
  unfold diagAvg
  congr 1
  funext i
  rw [avg_swap univ (prefixDirs i) (fun x v => f (line x v) x),
    avg_swap univ (prefixDirs i) (fun x v => avg (line x v) (f (line x v)))]
  congr 1
  funext v
  exact fixed_dir_reaverage v f

theorem diagAvg_whole_le (e : Finset Pt → Pt → ℝ) (w : Finset Pt → ℝ) {c : ℝ}
    (h : ∀ x v : Pt, w (line x v) ≤ c * avg (line x v) (e (line x v))) :
    diagAvg (fun S _ => w S) ≤ c * diagAvg e := by
  rw [diagAvg_reaverage e, ← diagAvg_scale]
  exact diagAvg_mono_sampled h

end Papers.LowTotalDegree.DiagonalSampling
