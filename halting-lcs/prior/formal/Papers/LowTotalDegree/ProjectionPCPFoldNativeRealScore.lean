module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeTickets
import Mathlib.Tactic

/-! Equality of the rational point masses gives equality of the whole
native Bell functional on arbitrary real correlators, not merely classical
or rational-valued answers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeRealScore

open Finset QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRepeated ProjectionPCPFoldNativeTable ProjectionPCPFoldNativeTickets
open ProjectionPCPNativeTicketTable ProjectionPCPVisiblePacket ProjectionPCPCompactXOR

def nativeRealScore (w : NormalizedWire) (corr : Questions → ℝ) : ℝ :=
  (w.1.map (fun s => (s.2 : ℝ) * corr s.1)).sum / w.2

theorem nativeScore_cast (w : NormalizedWire) (corr : Questions → ℚ) :
    (nativeScore w corr : ℝ) = nativeRealScore w (fun q => (corr q : ℝ)) := by
  unfold nativeScore nativeRealScore
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_list_sum, List.map_map, Function.comp_def,
    Rat.cast_mul, Rat.cast_intCast]

private theorem sum_list_finset {T I M : Type} [AddCommMonoid M]
    (l : List T) (s : Finset I) (f : T → I → M) :
    (l.map (fun t => ∑ i ∈ s, f t i)).sum = ∑ i ∈ s, (l.map (fun t => f t i)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

open scoped Classical in
theorem nativeRealScore_of_rational {I : Type} [Fintype I]
    (w : NormalizedWire) (a : I → ℝ) (key : I → Questions)
    (h : ∀ c : Questions → ℚ, (nativeScore w c : ℝ) = ∑ q, a q * (c (key q) : ℝ))
    (c : Questions → ℝ) :
    nativeRealScore w c = ∑ q, a q * c (key q) := by
  classical
  let names := (w.1.map Prod.fst).toFinset ∪ univ.image key
  let δ (j q : Questions) : ℝ := if q = j then 1 else 0
  have hexpand (q : Questions) (hq : q ∈ names) : c q = ∑ j ∈ names, δ j q * c j := by
    simp only [δ, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single_of_mem q hq]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  have hwire : nativeRealScore w c =
      ∑ j ∈ names, nativeRealScore w (δ j) * c j := by
    have hmap : w.1.map (fun s => (s.2 : ℝ) * c s.1) =
        w.1.map (fun s => ∑ j ∈ names, (s.2 : ℝ) * δ j s.1 * c j) := by
      apply List.map_congr_left
      intro s hs
      have hn : s.1 ∈ names := by
        apply mem_union_left
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [hexpand s.1 hn, Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    unfold nativeRealScore
    rw [hmap, sum_list_finset, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [List.sum_map_mul_right, div_mul_eq_mul_div]
  have hbell : (∑ q, a q * c (key q)) =
      ∑ j ∈ names, (∑ q, a q * δ j (key q)) * c j := by
    calc
      _ = ∑ q, ∑ j ∈ names, a q * δ j (key q) * c j := by
        refine sum_congr rfl fun q _ => ?_
        have hn : key q ∈ names := mem_union_right _ (mem_image.mpr ⟨q, mem_univ _, rfl⟩)
        rw [hexpand (key q) hn, Finset.mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  have hδ (j : Questions) : nativeRealScore w (δ j) = ∑ q, a q * δ j (key q) := by
    let d (x : Questions) : ℚ := if x = j then 1 else 0
    have hd (x : Questions) : (d x : ℝ) = δ j x := by by_cases he : x = j <;> simp [d, δ, he]
    simpa only [nativeScore_cast, hd] using h d
  rw [hwire, hbell]
  simp only [hδ]

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem nativeRealScore_foldTickets_eq_Bell (G : Game X Y (Fin 4) (ZMod 2))
    (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column) (ts : Tickets)
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    (hw : ∀ x y, (ProjectionPCPNativeTicketCorrect.tableWeight
      (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
    (π : X → Y → Fin 4 → ZMod 2) (hπ : ∀ x y a, π x y a = if col x y a then 1 else 0)
    {k : ℕ} {r : ℚ} (K : FixedKernel k r) (c : Questions → ℝ) :
    nativeRealScore (foldTable k (kernelRows K) (table ts)) c =
      ∑ q : Displayed ((Fin k → X) × (Fin k → Y)) (0 : Alice k) (0 : Bob k),
        coefficient (G.repeat k) (fun x y a i => π (x i) (y i) (a i)) 0 0 (r : ℝ) q *
          c (foldedQuestions (repeatedRows xe ye col (ticketMass xe ye col ts) q.1) q.2) :=
  nativeRealScore_of_rational _ _ _
    (nativeScore_foldTickets_eq_Bell xe ye col ts G hp hs hw π hπ K) c

end Papers.LowTotalDegree.ProjectionPCPFoldNativeRealScore
