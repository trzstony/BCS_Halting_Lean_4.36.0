module

public import Papers.LowTotalDegree.BCSHalting.FiniteCodeClasses
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-! The numerical distance gap in §7 turns the limiting correction
theorem into the sequence-level class tests used by finite extraction.
This module does not assume that any coordinate has an equivalence
relation, a uniform correction bound, or an exact module. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteCodeCorrectionThreshold

open Filter Topology

variable {I : Type*} {S : I → Type*} {C X : Type*} [PseudoMetricSpace X]

/-- S consists of low-defect finite signs; X is the limiting sign
space. The chosen lifts approach zero defect along the filter. -/
structure Input (l : Filter I) (S : I → Type*) (C X : Type*) [PseudoMetricSpace X] where
  point : (∀ i, S i) → X
  code : C → X
  coordinateDist : ∀ i, S i → S i → ℝ
  coordinateDist_self : ∀ i a, coordinateDist i a a = 0
  defect : ∀ i, S i → ℝ
  dist_limit : ∀ a b, Tendsto (fun i => coordinateDist i (a i) (b i)) l
    (𝓝 (dist (point a) (point b)))
  close_to_code : ∀ a, ∃ c, dist (point a) (code c) ≤ 1 / 100
  code_separated : ∀ a b, a ≠ b → (1 / 2 : ℝ) - 1 / 10000 ≤ dist (code a) (code b)
  lift_zero_defect : ∀ c, ∃ a, point a = code c ∧ Tendsto (fun i => defect i (a i)) l (𝓝 0)

namespace Input

variable {l : Filter I} (D : Input l S C X)

/-- Correction is unique in the manuscript's one-percent radius. -/
theorem unique_close (a : ∀ i, S i) {c d : C}
    (hc : dist (D.point a) (D.code c) ≤ 1 / 100)
    (hd : dist (D.point a) (D.code d) ≤ 1 / 100) : c = d := by
  by_contra hn
  have hdist := D.code_separated c d hn
  have ht := dist_triangle (D.code c) (D.point a) (D.code d)
  rw [dist_comm (D.code c) (D.point a)] at ht
  linarith only [hc, hd, hdist, ht]

noncomputable def chosen (a : ∀ i, S i) : C := (D.close_to_code a).choose

theorem chosen_close (a : ∀ i, S i) : dist (D.point a) (D.code (D.chosen a)) ≤ 1 / 100 :=
  (D.close_to_code a).choose_spec

/-- Equal corrections force the eventual distance to be below 1/4,
and distinct corrections force it to be above 1/4, uniformly in the
sense of arbitrary varying sequences. -/
noncomputable def toClassData : FiniteCodeClasses.Data l S C where
  near i a b := D.coordinateDist i a b < 1 / 4
  near_refl i a := by rw [D.coordinateDist_self]; norm_num
  defect := D.defect
  correct := D.chosen
  near_of_correct_eq a b he := by
    have hc := D.chosen_close a
    have hd := D.chosen_close b
    rw [← he] at hd
    have ht := dist_triangle (D.point a) (D.code (D.chosen a)) (D.point b)
    rw [dist_comm (D.code (D.chosen a)) (D.point b)] at ht
    have hm : dist (D.point a) (D.point b) < 1 / 4 := by linarith only [hc, hd, ht]
    exact (D.dist_limit a b).eventually (Iio_mem_nhds hm)
  far_of_correct_ne a b hn := by
    have hc := D.chosen_close a
    have hd := D.chosen_close b
    have hs := D.code_separated _ _ hn
    have h1 := dist_triangle (D.code (D.chosen a)) (D.point a) (D.code (D.chosen b))
    have h2 := dist_triangle (D.point a) (D.point b) (D.code (D.chosen b))
    rw [dist_comm (D.code (D.chosen a)) (D.point a)] at h1
    have hm : 1 / 4 < dist (D.point a) (D.point b) := by linarith only [hc, hd, hs, h1, h2]
    exact ((D.dist_limit a b).eventually (Ioi_mem_nhds hm)).mono fun _ hi => not_lt_of_gt hi
  lift c := by
    obtain ⟨a, ha, hd⟩ := D.lift_zero_defect c
    have hb : dist (D.point a) (D.code c) ≤ 1 / 100 := by rw [ha, dist_self]; norm_num
    exact ⟨a, D.unique_close a (D.chosen_close a) hb,
      fun ε hε => hd.eventually (Iio_mem_nhds hε)⟩

end Input

end Papers.LowTotalDegree.BCSHalting.FiniteCodeCorrectionThreshold
