module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeTickets
public import Papers.LowTotalDegree.ProjectionPCPFoldNativeLocalKeys
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! The native output is already coalesced on actual joint question triples.
An edge is identified by its two question names; over a fixed repeated edge
the retained kernel row is identified by its three representative codes. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeUnique

open Finset BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRepeated ProjectionPCPFoldNativeSupport ProjectionPCPFoldNativeTickets
open ProjectionPCPFoldNativeTable ProjectionPCPNativeTicketTable ProjectionPCPVisiblePacket
open ProjectionPCPNativeTableUnpack

private theorem tuples_nodup {α : Type} {p : List α} (h : p.Nodup) (k : ℕ) :
    (tuples p k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
      rw [tuples, List.nodup_flatMap]
      refine ⟨fun a _ => ih.map (fun x y h => (List.cons.inj h).2), h.imp ?_⟩
      intro a b hab x hx hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj hv.symm).1

private theorem lists_eq_from_pair
    {l : List Edge}
    (h : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2.1 = b.2.1 → a = b)
    {t u : List Edge} (ht : ∀ x ∈ t, x ∈ l) (hu : ∀ x ∈ u, x ∈ l)
    (hx : t.map Prod.fst = u.map Prod.fst) (hy : t.map (fun a => a.2.1) = u.map (fun a => a.2.1)) :
    t = u := by
  induction t generalizing u with
  | nil => cases u <;> simp_all
  | cons a t ih =>
      cases u with
      | nil => simp at hx
      | cons b u =>
          simp only [List.map_cons, List.cons.injEq] at hx hy
          have hb : a = b := h a (ht a List.mem_cons_self) b (hu b List.mem_cons_self) hx.1 hy.1
          exact congrArg₂ List.cons hb
            (ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
              (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hx.2 hy.2)

private theorem kernelRowIdentified {k : ℕ} {r : ℚ} (K : FixedKernel k r)
    {a b : KernelRow} (ha : a ∈ kernelRows K) (hb : b ∈ kernelRows K)
    (hcode : a.1 = b.1) (hrep : a.2.1 = b.2.1) : a = b := by
  obtain ⟨⟨p, q⟩, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨p', q'⟩, _, rfl⟩ := List.mem_map.mp hb
  have hp : p = p' := columnVectorCode_injective hcode
  have hq : q = q' := representativeCodes_injective hrep
  subst p'
  subst q'
  rfl

private theorem kernelRows_nodup {k : ℕ} {r : ℚ} (K : FixedKernel k r) :
    (kernelRows K).Nodup := by
  unfold kernelRows
  apply List.Nodup.map _ (Finset.nodup_toList _)
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  exact Prod.ext (columnVectorCode_injective (congrArg Prod.fst h))
    (representativeCodes_injective (congrArg (fun t => t.2.1) h))

private theorem emitted_heads {t u : List Edge} {a b : KernelRow}
    (h : (emit t a).1 = (emit u b).1) :
    t.map Prod.fst = u.map Prod.fst ∧
      t.map (fun x => x.2.1) = u.map (fun x => x.2.1) ∧ a.2.1 = b.2.1 := by
  exact ⟨congrArg (fun q => q.1.1) h, congrArg (fun q => q.2.1.1) h,
    Prod.ext (congrArg (fun q => q.1.2) h)
      (Prod.ext (congrArg (fun q => q.2.1.2) h) (congrArg (fun q => q.2.2.2) h))⟩

theorem repeatRows_joint_nodup {k : ℕ} {r : ℚ} (K : FixedKernel k r) (l : List Edge)
    (hl : l.Nodup)
    (hw : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2.1 = b.2.1 → a = b) :
    ((repeatRows k (kernelRows K) l).map Prod.fst).Nodup := by
  unfold repeatRows
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro t _
    rw [List.map_map]
    refine List.Nodup.map_on ?_ ((kernelRows_nodup K).filter _)
    intro a ha b hb he
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    exact kernelRowIdentified K ha'.1 hb'.1
      ((of_decide_eq_true ha'.2).symm.trans (of_decide_eq_true hb'.2)) (emitted_heads he).2.2
  · refine (List.Pairwise.and_mem.1 (tuples_nodup hl k)).imp ?_
    intro t u h q hq hq'
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hq hq'
    obtain ⟨a, _, haq⟩ := hq
    obtain ⟨b, _, hbq⟩ := hq'
    have ht := ((mem_tuples_iff l k t).mp h.1).2
    have hu := ((mem_tuples_iff l k u).mp h.2.1).2
    have he := emitted_heads (haq.trans hbq.symm)
    exact h.2.2 (lists_eq_from_pair hw ht hu he.1 he.2.1)

theorem compile_joint_nodup {k : ℕ} {r : ℚ} (K : FixedKernel k r)
    (p : List ProjectionPCPFoldNativeRows.Row)
    (hkey : (p.map (fun a => (a.1, a.2.1))).Nodup) :
    ((compile K p).1.map Prod.fst).Nodup := by
  have hl := (List.Nodup.of_map _ hkey).map encodeRow_injective
  have hw : ∀ a ∈ p.map encodeRow, ∀ b ∈ p.map encodeRow, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
    intro a ha b hb h₁ h₂
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
    exact congrArg encodeRow (List.inj_on_of_nodup_map hkey ha' hb'
      (Prod.ext (wordCode_injective h₁) (wordCode_injective h₂)))
  unfold compile foldWire normalizedWire
  exact (repeatRows_joint_nodup K _ hl hw).sublist (List.filter_sublist.map Prod.fst)

theorem typedKeys_nodup_of_positions {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key)
    (col : X → Y → Column) (n : X → Y → ℕ) (p : List ProjectionPCPFoldNativeRows.Row)
    (e : Fin p.length ≃ PositiveEdge n)
    (he : ∀ i, p[i] = concreteRow xe ye col n (e i).val) :
    (p.map (fun a => (a.1, a.2.1))).Nodup := by
  rw [List.nodup_map_iff_inj_on]
  · intro a ha b hb h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have h₁ := he ⟨i, hi⟩
    have h₂ := he ⟨j, hj⟩
    change p[i] = _ at h₁
    change p[j] = _ at h₂
    rw [h₁, h₂] at h ⊢
    have he' : (e ⟨i, hi⟩).val = (e ⟨j, hj⟩).val :=
      Prod.ext (xe.injective (congrArg Prod.fst h)) (ye.injective (congrArg Prod.snd h))
    exact congrArg (concreteRow xe ye col n) he'
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j h
    change p[i] = p[j] at h
    rw [he i, he j] at h
    exact e.injective (Subtype.ext (concreteRow_injective xe ye col n xe.injective ye.injective h))

theorem foldTickets_joint_nodup {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key)
    (col : X → Y → Column) (ts : Tickets)
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    {k : ℕ} {r : ℚ} (K : FixedKernel k r) :
    ((foldTable k (kernelRows K) (table ts)).1.map Prod.fst).Nodup := by
  obtain ⟨e, he⟩ := typedRows_positions xe ye col ts hp hs
  exact compile_joint_nodup K _ (typedKeys_nodup_of_positions xe ye col _ _ e he)

end Papers.LowTotalDegree.ProjectionPCPFoldNativeUnique
