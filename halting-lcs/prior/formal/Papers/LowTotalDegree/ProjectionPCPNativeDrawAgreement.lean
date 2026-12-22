module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawMembership
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLiveDraw
import Mathlib.Tactic

/-! Exact reconstruction from the elementary ranges of the private
sampler. The field implementation can prove the range identities once,
rather than unfold arithmetic separately for each draw constructor. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNativeDrawAgreement

open Finset ProjectionPCPShortTables ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitNativeDrawDenominator
open ProjectionPCPFieldBitNativeDrawSupport ProjectionPCPFieldBitNativeDrawMembership
open ProjectionPCPFieldBitNativeDrawCodec ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeLiveDraw BCSHalting.LocalVerifierSampler

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable (C : Config F m ℓ q) (e : F ≃ Fin q) (w : F ↪ Word)
  (p : Context × List JobWire)

structure ExactRanges : Prop where
  jobsExact : ∀ j : JobWire, j ∈ p.2 ↔
    ∃ x : Job F m ℓ, jobWire e w x = j
  lineExact : ∀ l : LineWire, l ∈ p.1.1.1 ↔
    ∃ x : Line F s, lineWire e x = l
  fieldExact : ∀ a : Word, a ∈ p.1.1.2 ↔ ∃ x : F, w x = a
  pointsExact : ∀ a : PointWire, a ∈ p.1.2 ↔ ∃ x : Fin s → F, pointWire w x = a
  outerExact : ∀ (j : Job F m ℓ) (t : F),
    w t ∈ outerAllowed (p.1, jobWire e w j) ↔ t ∈ outerParameters C j
  innerExact : ∀ (j : Job F m ℓ) (t : F),
    w t ∈ ProjectionPCPFieldBitNativeDrawSupport.innerAllowed (p.1, jobWire e w j) ↔
      t ∈ ProjectionPCPFieldSampler.innerAllowed C j

variable {C e w p} (h : ExactRanges (s := s) C e w p)
include h

theorem draw_mem_iff_allowed (r : Draw F m ℓ s) :
    drawWire e w r ∈ draws p ↔ allowed C r := by
  have hj (j : Job F m ℓ) : jobWire e w j ∈ p.2 := (h.jobsExact _).mpr ⟨j, rfl⟩
  rw [draws_mem]
  cases r with
  | line j l t =>
    change (jobWire e w j ∈ p.2 ∧ (lineWire e l, w t) ∈ lineArgs (p.1, jobWire e w j)) ↔ True
    exact iff_true_intro
      ⟨hj j, (lineArgs_mem _ _ _).mpr ⟨(h.lineExact _).mpr ⟨l, rfl⟩,
        (h.fieldExact _).mpr ⟨t, rfl⟩⟩⟩
  | inner j t v u =>
    change (jobWire e w j ∈ p.2 ∧ ((w t, pointWire w v), w u) ∈ innerArgs (p.1, jobWire e w j)) ↔
      t ∈ outerParameters C j ∧ u ∈ ProjectionPCPFieldSampler.innerAllowed C j
    rw [innerArgs_mem, h.outerExact, h.innerExact]
    exact ⟨fun a => ⟨a.2.1, a.2.2.2⟩, fun a => ⟨hj j, a.1, (h.pointsExact _).mpr ⟨v, rfl⟩, a.2⟩⟩
  | outer j t v =>
    change (jobWire e w j ∈ p.2 ∧ (w t, pointWire w v) ∈ curveArgs (p.1, jobWire e w j)) ↔
      t ∈ outerParameters C j
    rw [curveArgs_mem, h.outerExact]
    exact ⟨fun a => a.2.1, fun a => ⟨hj j, a, (h.pointsExact _).mpr ⟨v, rfl⟩⟩⟩

theorem draw_mem_iff_exists (d : DrawWire) :
    d ∈ draws p ↔ ∃ r : Draw F m ℓ s, allowed C r ∧ drawWire e w r = d := by
  constructor
  · intro hd
    suffices he : ∃ r : Draw F m ℓ s, drawWire e w r = d by
      obtain ⟨r, rfl⟩ := he
      exact ⟨r, (draw_mem_iff_allowed h r).mp hd, rfl⟩
    have hh := (draws_mem p d).mp hd
    rcases d with ⟨j,l,t⟩ | (⟨j,⟨t,v⟩,u⟩ | ⟨j,t,v⟩)
    · obtain ⟨x, hx⟩ := (h.jobsExact j).mp hh.1
      obtain ⟨hl, ht⟩ := (lineArgs_mem (p.1,j) l t).mp hh.2
      obtain ⟨l', hl'⟩ := (h.lineExact l).mp hl
      obtain ⟨t', ht'⟩ := (h.fieldExact t).mp ht
      exact ⟨.line x l' t', by rw [drawWire, hx, hl', ht']⟩
    · obtain ⟨x, hx⟩ := (h.jobsExact j).mp hh.1
      obtain ⟨ht, hv, hu⟩ := (innerArgs_mem (p.1,j) t u v).mp hh.2
      obtain ⟨t', ht'⟩ := (h.fieldExact t).mp (List.mem_of_mem_drop ht)
      obtain ⟨v', hv'⟩ := (h.pointsExact v).mp hv
      obtain ⟨u', hu'⟩ := (h.fieldExact u).mp (List.mem_of_mem_drop hu)
      exact ⟨.inner x t' v' u', by rw [drawWire, hx, ht', hv', hu']⟩
    · obtain ⟨x, hx⟩ := (h.jobsExact j).mp hh.1
      obtain ⟨ht, hv⟩ := (curveArgs_mem (p.1,j) t v).mp hh.2
      obtain ⟨t', ht'⟩ := (h.fieldExact t).mp (List.mem_of_mem_drop ht)
      obtain ⟨v', hv'⟩ := (h.pointsExact v).mp hv
      exact ⟨.outer x t' v', by rw [drawWire, hx, ht', hv']⟩
  · rintro ⟨r, hA, rfl⟩
    exact (draw_mem_iff_allowed h r).mpr hA

open Classical in
theorem draws_perm (hm : 0 < m) (hl : 0 < ℓ) (hn : (draws p).Nodup) :
    (draws p).Perm
      (((univ.filter (fun r : Draw F m ℓ s => 0 < drawMass C r)).toList).map (drawWire e w)) := by
  refine (List.perm_ext_iff_of_nodup hn ((nodup_toList _).map (drawWire_injective e w))).mpr ?_
  intro a
  simp only [draw_mem_iff_exists h, List.mem_map, mem_toList, mem_filter, mem_univ, true_and,
    drawMass_pos_iff C hm hl]

end Papers.LowTotalDegree.ProjectionPCPNativeDrawAgreement
