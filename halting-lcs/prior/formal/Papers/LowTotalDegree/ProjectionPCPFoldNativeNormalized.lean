module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeUnique
import Mathlib.Tactic

/-! The actual ticket-built folded Bell wire has no repeated joint keys,
has a positive normalization denominator, and its exact rational
coefficients have total absolute mass one. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeNormalized

open Finset QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRepeated ProjectionPCPFoldNativeTickets ProjectionPCPFoldNativeTable
open ProjectionPCPFoldNativeLocalKeys ProjectionPCPFoldNativeUnique
open ProjectionPCPNativeTicketTable ProjectionPCPVisiblePacket ProjectionPCPShortNativeSlots
open ProjectionPCPNativeTicketCorrect ProjectionPCPCompactXOR

theorem displayedKey_injective {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key)
    (col : X → Y → Column) (n : X → Y → ℕ) (k : ℕ) :
    Function.Injective (fun q : Displayed ((Fin k → X) × (Fin k → Y))
      (0 : Alice k) (0 : Bob k) => foldedQuestions (repeatedRows xe ye col n q.1) q.2) := by
  intro q q' h
  dsimp only at h
  rw [foldedQuestions_local, foldedQuestions_local] at h
  have ha := localKey_injective xe (0 : Alice k) xe.injective (congrArg Prod.fst h)
  have hb := localKey_injective ye (0 : Bob k) ye.injective (congrArg (fun z => z.2.1) h)
  have hc := localKey_injective xe (0 : Alice k) xe.injective (congrArg (fun z => z.2.2) h)
  have hx : q.1.1 = q'.1.1 :=
    congrArg (fun z : (Fin k → X) × Rep (0 : Alice k) => z.1) ha
  have hy : q.1.2 = q'.1.2 :=
    congrArg (fun z : (Fin k → Y) × Rep (0 : Bob k) => z.1) hb
  have hf : q.2.1 = q'.2.1 :=
    congrArg (fun z : (Fin k → X) × Rep (0 : Alice k) => z.2) ha
  have hg : q.2.2.1 = q'.2.2.1 :=
    congrArg (fun z : (Fin k → Y) × Rep (0 : Bob k) => z.2) hb
  have hh : q.2.2.2 = q'.2.2.2 :=
    congrArg (fun z : (Fin k → X) × Rep (0 : Alice k) => z.2) hc
  exact Prod.ext (Prod.ext hx hy) (Prod.ext hf (Prod.ext hg hh))

private theorem sum_div_list {T : Type} (l : List T) (f : T → ℚ) (a : ℚ) :
    (l.map (fun t => f t / a)).sum = (l.map f).sum / a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, add_div]

theorem normalizedWire_absMass_one (k : ℕ) (K : List KernelRow) (p : List Edge)
    (hD : 0 < (normalizedWire k K p).2) :
    let w := normalizedWire k K p
    (w.1.map (fun z => |(z.2 : ℚ) / w.2|)).sum = 1 := by
  let w := normalizedWire k K p
  have hN : 0 < (w.2 : ℚ) := by exact_mod_cast hD
  have hcast : (Nat.cast ∘ Int.natAbs ∘ Prod.snd : SignedRow → ℚ) =
      fun s => |(s.2 : ℚ)| := funext fun s => (Nat.cast_natAbs s.2).trans Int.cast_abs
  have hMass : (w.2 : ℚ) = (w.1.map (fun s => |(s.2 : ℚ)|)).sum := by
    unfold w normalizedWire
    dsimp only
    rw [Nat.cast_list_sum, List.map_map, hcast]
  change (w.1.map (fun z => |(z.2 : ℚ) / w.2|)).sum = 1
  simp only [abs_div, abs_of_pos hN]
  rw [sum_div_list, ← hMass, div_self hN.ne']

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem foldTickets_denominator_pos (G : Game X Y (Fin 4) (ZMod 2))
    (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column) (ts : Tickets)
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    (hw : ∀ x y, (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
    (π : X → Y → Fin 4 → ZMod 2) (hπ : ∀ x y a, π x y a = if col x y a then 1 else 0)
    {k : ℕ} {r : ℚ} (hr : 0 < (r : ℝ)) (hr₁ : (r : ℝ) ≤ 1) (K : FixedKernel k r) :
    0 < (foldTable k (kernelRows K) (table ts)).2 := by
  classical
  let F := foldTable k (kernelRows K) (table ts)
  let key := fun q : Displayed ((Fin k → X) × (Fin k → Y)) (0 : Alice k) (0 : Bob k) =>
    foldedQuestions (repeatedRows xe ye col (ticketMass xe ye col ts) q.1) q.2
  let coef := coefficient (G.repeat k) (fun x y a i => π (x i) (y i) (a i)) 0 0 (r : ℝ)
  let c (p : Questions) : ℚ := if h : ∃ q, key q = p then
    (if 0 ≤ coef (Classical.choose h) then 1 else -1) else 0
  have hc (q) : (c (key q) : ℝ) = if 0 ≤ coef q then 1 else -1 := by
    have hq : ∃ t, key t = key q := ⟨q, rfl⟩
    have he : Classical.choose hq = q :=
      displayedKey_injective xe ye col (ticketMass xe ye col ts) k (Classical.choose_spec hq)
    simp only [c, dite_eq_left hq, he]
    split <;> norm_num
  have hs' : (nativeScore F c : ℝ) = 1 := by
    rw [nativeScore_foldTickets_eq_Bell xe ye col ts G hp hs hw π hπ K c]
    change (∑ q, coef q * (c (key q) : ℝ)) = 1
    simp_rw [hc]
    have hsign (q) : coef q * (if 0 ≤ coef q then 1 else -1) = |coef q| := by
      split_ifs with hne
      · rw [mul_one, abs_of_nonneg hne]
      · rw [abs_of_neg (lt_of_not_ge hne)]
        ring
    simp_rw [hsign]
    exact norm_one (G.repeat k) _ _ _ _ hr hr₁
  by_contra! hzero
  have hz : F.2 = 0 := Nat.eq_zero_of_le_zero hzero
  rw [nativeScore, hz] at hs'
  norm_num at hs'

omit [DecidableEq X] [DecidableEq Y] in
theorem foldTickets_normalized (G : Game X Y (Fin 4) (ZMod 2))
    (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column) (ts : Tickets)
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    (hw : ∀ x y, (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
    (π : X → Y → Fin 4 → ZMod 2) (hπ : ∀ x y a, π x y a = if col x y a then 1 else 0)
    {k : ℕ} {r : ℚ} (hr : 0 < (r : ℝ)) (hr₁ : (r : ℝ) ≤ 1) (K : FixedKernel k r) :
    let w := foldTable k (kernelRows K) (table ts)
    0 < w.2 ∧ (w.1.map Prod.fst).Nodup ∧
      (w.1.map (fun z => |(z.2 : ℚ) / w.2|)).sum = 1 := by
  classical
  have hD := foldTickets_denominator_pos G xe ye col ts hp hs hw π hπ hr hr₁ K
  exact ⟨hD, foldTickets_joint_nodup xe ye col ts hp hs K,
    normalizedWire_absMass_one k (kernelRows K) _ hD⟩

end Papers.LowTotalDegree.ProjectionPCPFoldNativeNormalized
