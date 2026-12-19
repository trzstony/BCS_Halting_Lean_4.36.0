module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeIndexSum
public import Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativeReadback
import Mathlib.Tactic

/-! Reorder the actual positive ShortCoin enumeration to match the
field-draw-major native ticket loops. Multiplicities, not just supports,
are retained even when several hidden branches give the same ticket. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeTicketPermutation

open Finset Papers.LowTotalDegree.Tuple BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass
open ProjectionPCPFieldBitGameCoins ProjectionPCPFieldBitCoinMass
open ProjectionPCPFieldBitExplicitGame ProjectionPCPFieldBitTicketDenominators
open ProjectionPCPFieldBitTicketBridge ProjectionPCPNativeTicketPush
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPExplicitProjection
open ProjectionPCPShortOccurrence
open ProjectionPCPNativeTicketTable ProjectionPCPShortNativeBranchExact
open ProjectionPCPShortNativeConstraintExact ProjectionPCPShortNativeReadback
open ProjectionPCPShortNativeIndexSum ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeVisibleKeys
open scoped BigOperators

def indicator {A : Type} [BEq A] (t a : A) : ℕ := if (a == t) = true then 1 else 0

private theorem count_map_sum {I A : Type} [BEq A] (l : List I) (f : I → A) (t : A) :
    (l.map f).count t = (l.map (fun i => indicator t (f i))).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.count_cons, List.sum_cons, indicator, ih]
    exact Nat.add_comm _ _

private theorem count_univ_map {I A : Type} [Fintype I] [BEq A] (f : I → A) (t : A) :
    ((univ : Finset I).toList.map f).count t = ∑ i, indicator t (f i) := by
  rw [count_map_sum, Finset.sum_map_toList]

private theorem count_ofFn {A : Type} [BEq A] {n : ℕ} (f : Fin n → A) (t : A) :
    (List.ofFn f).count t = ∑ i, indicator t (f i) := by
  rw [List.ofFn_eq_map, count_map_sum, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem count_toList_flatMap {I A : Type} [BEq A] (s : Finset I)
    (f : I → List A) (t : A) :
    (s.toList.flatMap f).count t = ∑ i ∈ s, (f i).count t := by
  simp only [List.count_flatMap, Finset.sum_map_toList, Function.comp_apply]

private theorem count_ofFn_flatMap {I A : Type} [BEq A] {n : ℕ} (g : Fin n → I)
    (f : I → List A) (t : A) :
    ((List.ofFn g).flatMap f).count t = ∑ i, (f (g i)).count t := by
  simp only [List.count_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (e : F ≃ Fin q) (word : F ↪ List Bool)

local notation "S" => ShortCoin basis C read hs hRead sign
local notation "Draw" => ProjectionPCPFieldBitDraw.Draw F m ℓ s
local notation "key" => nameKey e word
local notation "U" => underUniform basis C read hs hRead sign
local notation "T" => underTested basis C read hs hRead sign
local notation "R" => underRepair basis C read hs hRead sign
local notation "D" => underDraw basis C read hs hRead sign

def ticketOfCoin (a : S) : Ticket :=
  let p := shortQuestions basis C read hs hRead sign a
  rawTicket key p.1 p.2 (shortDenominator C basis read hs hRead sign a)

set_option maxHeartbeats 750000 in
-- The actual encoders restrict the same raw words to the supported visible names.
theorem ticketOfCoin_on_support (a : ActualDraw basis C read hs hRead sign) :
    reciprocalTicket (actualQuestions basis C read hs hRead sign)
      (liveDenominator basis C read hs hRead sign)
      (jointlyEncoded basis C read hs hRead sign e word) a =
      ticketOfCoin basis C read hs hRead sign e word a.val := by
  rfl

omit [Algebra Bit F] in
def semanticUniform (r : Draw) (i : Fin 2) : Tickets :=
  (univ : Finset (Point (Width k (endpoint C r i)) Bit)).toList.flatMap (fun a =>
    (univ : Finset (Partner a)).toList.flatMap (fun b =>
      uniformAt key (endpoint C r i) (drawDenominator C r) (chosenPair a b)))

def semanticConstraints (r : Draw) : Tickets :=
  (univ : Finset (Point (Width k (right C r)) Bit)).toList.flatMap (fun v =>
    (List.ofFn (fun j : Fin 4 => j)).flatMap (fun j =>
      semanticCase key (coinRow basis C read hs hRead sign ⟨r, v, j⟩)
        (coinDenominator C ⟨r, v, j⟩)))

def semanticDraw (r : Draw) : Tickets :=
  semanticUniform (k := k) C e word r 0 ++ semanticUniform (k := k) C e word r 1 ++
    semanticConstraints basis C read hs hRead sign e word r

local notation "countAt" =>
  fun t a => indicator t (ticketOfCoin basis C read hs hRead sign e word a)

set_option maxHeartbeats 1000000 in
-- The chosen-pair equivalence converts pointed pairs to the actual ordered pairs.
theorem count_uniform (t : Ticket) (r : Draw) :
    ((semanticUniform (k := k) C e word r 0 ++ semanticUniform (k := k) C e word r 1)).count t =
      U (countAt t) r := by
  have hi (i : Fin 2) : (semanticUniform (k := k) C e word r i).count t =
      ∑ p : OrderedPair (Width k (endpoint C r i)) Bit, ∑ a : Fin 3,
        (countAt t) (.inl ⟨r, i, p, a⟩) := by
    simp only [semanticUniform, count_toList_flatMap, uniformAt, count_ofFn]
    let g (p : OrderedPair (Width k (endpoint C r i)) Bit) :=
      ∑ a : Fin 3, countAt t (.inl ⟨r, i, p, a⟩)
    let E : ((a : Point (Width k (endpoint C r i)) Bit) × Partner a) ≃
        OrderedPair (Width k (endpoint C r i)) Bit := orderedEquiv
    change (∑ a, ∑ b : Partner a, g (E ⟨a, b⟩)) = ∑ p, g p
    exact (Fintype.sum_sigma (fun a => g (E a))).symm.trans
      (Fintype.sum_equiv E _ _ (fun _ => rfl))
  rw [List.count_append, hi, hi, underUniform, Fin.sum_univ_two]

set_option maxHeartbeats 1100000 in
-- Reducing the three live constructors identifies every positional repair denominator.
theorem count_case (t : Ticket) (c : Coin C s k) :
    (semanticCase key (coinRow basis C read hs hRead sign c) (coinDenominator C c)).count t =
      T (countAt t) c + R (countAt t) c := by
  simp only [semanticCase, List.count_append, count_ofFn, count_ofFn_flatMap,
    count_toList_flatMap, repairAt, underTested, underRepair]
  rfl

theorem count_semanticDraw (t : Ticket) (r : Draw) :
    (semanticDraw basis C read hs hRead sign e word r).count t = D (countAt t) r := by
  unfold semanticDraw
  rw [List.count_append, count_uniform basis C read hs hRead sign e word]
  simp only [semanticConstraints, count_toList_flatMap, count_ofFn_flatMap, count_case, underDraw]

set_option maxHeartbeats 1100000 in
-- Compare actual list multiplicities after summing the three private branches by draw.
theorem semanticTickets_perm :
    ((univ.filter (fun r : Draw => 0 < drawMass C r)).toList.flatMap
      (semanticDraw basis C read hs hRead sign e word)).Perm
      (canonicalTickets basis C read hs hRead sign e word) := by
  apply List.perm_iff_count.mpr
  intro t
  simp only [count_toList_flatMap, count_semanticDraw]
  rw [← sum_live_rearrange]
  change _ = ((univ : Finset (ActualDraw basis C read hs hRead sign)).toList.map
    (reciprocalTicket (actualQuestions basis C read hs hRead sign)
      (liveDenominator basis C read hs hRead sign)
      (jointlyEncoded basis C read hs hRead sign e word))).count t
  rw [count_univ_map]
  simp only [ticketOfCoin_on_support]

/-- Exact per-draw multiplicities and the positive field-draw enumeration suffice
for the actual native list. This does not prescribe how either list is computed. -/
theorem flatMap_tickets_perm {A : Type} (inputs : List A) (drawWire : Draw → A)
    (emit : A → Tickets)
    (hDraws : inputs.Perm
      ((univ.filter (fun r : Draw => 0 < drawMass C r)).toList.map drawWire))
    (hEach : ∀ r : Draw, 0 < drawMass C r →
      (emit (drawWire r)).Perm (semanticDraw basis C read hs hRead sign e word r)) :
    (inputs.flatMap emit).Perm (canonicalTickets basis C read hs hRead sign e word) := by
  refine (hDraws.flatMap_right emit).trans ?_
  rw [List.flatMap_map]
  let live : List Draw := (univ.filter (fun r : Draw => 0 < drawMass C r)).toList
  have hp : (live.flatMap (emit ∘ drawWire)).Perm
      (live.flatMap (semanticDraw basis C read hs hRead sign e word)) := by
    apply List.Perm.flatMap_left
    intro r hr
    have hr' : r ∈ univ.filter (fun x : Draw => 0 < drawMass C x) :=
      mem_toList.mp hr
    exact hEach r (mem_filter.mp hr').2
  exact hp.trans (semanticTickets_perm basis C read hs hRead sign e word)

end Papers.LowTotalDegree.ProjectionPCPShortNativeTicketPermutation
