module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawSupport
import Mathlib.Tactic

/-! Membership in the actual native nested field-coin enumeration. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawMembership

open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawSupport

def drawJob : DrawWire → JobWire
  | .inl (j, _) | .inr (.inl (j, _)) | .inr (.inr (j, _)) => j

def drawArgsValid (c : Context) : DrawWire → Prop
  | .inl (j, x) => x ∈ lineArgs (c, j)
  | .inr (.inl (j, x)) => x ∈ innerArgs (c, j)
  | .inr (.inr (j, x)) => x ∈ curveArgs (c, j)

theorem drawsAt_mem (p : DrawInput) (d : DrawWire) :
    d ∈ drawsAt p ↔ drawJob d = p.2 ∧ drawArgsValid p.1 d := by
  rcases d with ⟨j, ⟨⟨a, b⟩, t⟩⟩ | (⟨j, ⟨⟨t, w⟩, u⟩⟩ | ⟨j, ⟨t, w⟩⟩) <;>
    by_cases h : j = p.2 <;> simp_all [drawsAt, drawJob, drawArgsValid, List.mem_map, eq_comm]

theorem draws_mem (p : Context × List JobWire) (d : DrawWire) :
    d ∈ draws p ↔ drawJob d ∈ p.2 ∧ drawArgsValid p.1 d := by
  simp only [draws, List.mem_flatMap, drawsAt_mem]
  constructor
  · rintro ⟨j, hj, rfl, h⟩
    exact ⟨hj, h⟩
  · rintro ⟨h, ha⟩
    exact ⟨drawJob d, h, rfl, ha⟩

theorem jobs_nodup (p : JobInput) (hL : p.1.1.Nodup) (hP : p.2.Nodup) : (jobs p).Nodup := by
  unfold jobs clauseJobs
  have hL' := hL.map (show Function.Injective (Sum.inl : LineWire → JobWire) from Sum.inl_injective)
  have hP' := ((List.nodup_range (n := p.1.2)).product hP).map
    (show Function.Injective (Sum.inr : ℕ × PointWire → JobWire) from Sum.inr_injective)
  apply hL'.append hP'
  rw [List.disjoint_left]
  intro x hx hy
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hy
  cases ha

theorem drawsAt_nodup (p : DrawInput) (hL : p.1.1.1.Nodup)
    (hF : p.1.1.2.Nodup) (hP : p.1.2.Nodup) : (drawsAt p).Nodup := by
  have hLa : (lineArgs p).Nodup := hL.product hF
  have hOuter : (outerAllowed p).Nodup := hF.sublist (List.drop_sublist _ _)
  have hInner : (innerAllowed p).Nodup := hF.sublist (List.drop_sublist _ _)
  have hOa : (curveArgs p).Nodup := hOuter.product hP
  have hIa : (innerArgs p).Nodup := hOa.product hInner
  have hL' := hLa.map (show Function.Injective (fun x => (.inl (p.2, x) : DrawWire)) from
    fun _ _ he => congrArg Prod.snd (Sum.inl.inj he))
  have hO' := hOa.map (show Function.Injective (fun x => (.inr (.inr (p.2, x)) : DrawWire)) from
    fun _ _ he => congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he)))
  have hI' := hIa.map (show Function.Injective (fun x => (.inr (.inl (p.2, x)) : DrawWire)) from
    fun _ _ he => congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj he)))
  have hLI : List.Disjoint ((lineArgs p).map (fun x => (.inl (p.2, x) : DrawWire)))
      ((innerArgs p).map (fun x => .inr (.inl (p.2, x)))) := by
    rw [List.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
    cases hb
  have hO : List.Disjoint (((lineArgs p).map (fun x => (.inl (p.2, x) : DrawWire))) ++
      ((innerArgs p).map (fun x => .inr (.inl (p.2, x)))))
      ((curveArgs p).map (fun x => .inr (.inr (p.2, x)))) := by
    rw [List.disjoint_left]
    intro x hx hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨a, _, ha⟩ := List.mem_map.mp h
      cases ha
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp h
      exact Sum.inl_ne_inr (Sum.inr.inj hb)
  exact (hL'.append hI' hLI).append hO' hO

theorem draws_nodup (p : Context × List JobWire) (hJ : p.2.Nodup)
    (hL : p.1.1.1.Nodup) (hF : p.1.1.2.Nodup) (hP : p.1.2.Nodup) : (draws p).Nodup := by
  unfold draws
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => drawsAt_nodup (p.1, j) hL hF hP, hJ.imp ?_⟩
  intro a b h
  change List.Disjoint (drawsAt (p.1, a)) (drawsAt (p.1, b))
  rw [List.disjoint_left]
  intro d ha hb
  exact h (((drawsAt_mem _ _).mp ha).1.symm.trans ((drawsAt_mem _ _).mp hb).1)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawMembership
