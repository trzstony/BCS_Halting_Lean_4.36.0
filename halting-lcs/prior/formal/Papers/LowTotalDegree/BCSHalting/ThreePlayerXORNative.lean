module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic

/-! Native polynomial-time wire construction for the constant-repetition
XOR/Bell reduction. All edge weights have a common denominator; a fixed
conditional signed kernel also has a common denominator. Those denominators
cancel at normalization, so the wire output can use exact binary integers. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNative

open Turing.MultiTapeTM ComputableInPolyTime

/-- Left question, right question, projection code, integer weight. -/
abbrev Edge := ℕ × ℕ × ℕ × ℕ

/-- Repeated projection-code vector, three representative codes, and the
precomputed conditional signed integer mass. -/
abbrev KernelRow := List ℕ × (ℕ × ℕ × ℕ) × ℤ

abbrev Question := List ℕ × ℕ
abbrev Questions := Question × Question × Question
abbrev SignedRow := Questions × ℤ
abbrev NormalizedWire := List SignedRow × ℕ

local notation "encEdge" => encPair encNat (encPair encNat (encPair encNat encNat))
local notation "encQuestion" => encPair (encList encNat) encNat
local notation "encQuestions" => encPair encQuestion (encPair encQuestion encQuestion)
local notation "encRow" => encPair encQuestions encIntBin

/-- Enumerate all ordered edge tuples of exactly the fixed repetition length. -/
def tuples {α : Type} (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => l.flatMap fun a => (tuples l k).map (a :: ·)

theorem tuples_polytime {α : Type} (enc : α ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (fun l => tuples l k) (encList enc) (encList (encList enc)) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    simp only [tuples]
    refine flatMapWithInput id' ?_
    have hp := id' (encIn := encPair (encList enc) enc)
    refine mapWithInput (ih.comp hp.fst') ?_
    have hq := id' (encIn := encPair (encPair (encList enc) enc) (encList enc))
    exact cons' hq.fst'.snd' hq.snd'

/-- Lexicographic traversal of the original finite support, with repetition. -/
theorem mem_tuples_iff {α : Type} (l : List α) (k : ℕ) (t : List α) :
    t ∈ tuples l k ↔ t.length = k ∧ ∀ a ∈ t, a ∈ l := by
  induction k generalizing t with
  | zero => cases t <;> simp [tuples]
  | succ k ih =>
    cases t with
    | nil => simp [tuples, List.mem_flatMap]
    | cons a t =>
      simp only [tuples, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.mem_cons]
      constructor
      · rintro ⟨a', ha', t', ht', ha, ht⟩
        have hA : a ∈ l := ha ▸ ha'
        have hT : t ∈ tuples l k := ht ▸ ht'
        rcases (ih t).mp hT with ⟨hlen, hmem⟩
        exact ⟨hlen, fun a' ha' => ha'.elim (fun he => he.symm ▸ hA) (hmem a')⟩
      · rintro ⟨hlen, hmem⟩
        exact ⟨a, hmem a (Or.inl rfl), t,
          (ih t).mpr ⟨hlen, fun a' ha' => hmem a' (Or.inr ha')⟩, rfl, rfl⟩

/-- Form one concrete folded question and its signed integer coefficient. -/
def emit (t : List Edge) (k : KernelRow) : SignedRow :=
  let xs := t.map Prod.fst
  let ys := t.map (fun a => a.2.1)
  let rep := k.2.1
  (((xs, rep.1), (ys, rep.2.1), (xs, rep.2.2)),
    ((t.map (fun a => (a.2.2.2 : ℤ))).prod) * k.2.2)

private theorem emit_polytime (k : KernelRow) :
    ComputableInPolyTime (fun t => emit t k) (encList encEdge) encRow := by
  have hx : ComputableInPolyTime (fun t : List Edge => t.map Prod.fst)
      (encList encEdge) (encList encNat) := map (by fun_prop)
  have hy : ComputableInPolyTime (fun t : List Edge => t.map (fun a => a.2.1))
      (encList encEdge) (encList encNat) := map (by fun_prop)
  have hw : ComputableInPolyTime (fun t : List Edge => t.map (fun a => (a.2.2.2 : ℤ)))
      (encList encEdge) (encList encIntBin) := map (by fun_prop)
  have hquestions : ComputableInPolyTime
      (fun t => (emit t k).1) (encList encEdge) encQuestions :=
    (hx.prod (const k.2.1.1)).prod ((hy.prod (const k.2.1.2.1)).prod
      (hx.prod (const k.2.1.2.2)))
  have hmass : ComputableInPolyTime (fun t => (emit t k).2) (encList encEdge) encIntBin :=
    (intBin_prod.comp hw).intBin_mul' (const k.2.2)
  exact hquestions.prod hmass

/-- Coalescing is done independently for each repeated projection code.
The supplied constant table has already canceled equal folded triples. -/
def repeatRows (k : ℕ) (kernel : List KernelRow) (l : List Edge) : List SignedRow :=
  (tuples l k).flatMap fun t =>
    (kernel.filter (fun row => decide (t.map (fun a => a.2.2.1) = row.1))).map (emit t)

theorem repeatRows_polytime (k : ℕ) (kernel : List KernelRow) :
    ComputableInPolyTime (repeatRows k kernel) (encList encEdge) (encList encRow) := by
  have hk : ComputableInPolyTime
      (fun t : List Edge => t.map (fun a => a.2.2.1)) (encList encEdge) (encList encNat) :=
    map (by fun_prop)
  have hf := mapFilterConst kernel
    (fun row _ => decide_eq' hk (const row.1)) (fun row _ => emit_polytime row)
  exact flatMapWithInput (tuples_polytime encEdge k) (hf.comp (snd _ _))

theorem mem_repeatRows_iff (k : ℕ) (kernel : List KernelRow) (l : List Edge) (row : SignedRow) :
    row ∈ repeatRows k kernel l ↔
      ∃ t ∈ tuples l k, ∃ q ∈ kernel, t.map (fun a => a.2.2.1) = q.1 ∧ emit t q = row := by
  simp [repeatRows, List.mem_flatMap]

/-- The same output encodes a probability distribution with one denominator,
or a signed Bell functional with unit absolute mass. The zero rows are omitted. -/
def normalizedWire (k : ℕ) (kernel : List KernelRow) (l : List Edge) : NormalizedWire :=
  let rows := (repeatRows k kernel l).filter fun row => !(decide (row.2 = 0))
  (rows, (rows.map (Int.natAbs ∘ Prod.snd)).sum)

/-- A literal native Turing polynomial-time certificate for the wire
constructor, uniform in the variable game table. Neither the fixed
repetition count nor the fixed conditional kernel is a runtime input. -/
theorem normalizedWire_polytime (k : ℕ) (kernel : List KernelRow) :
    ComputableInPolyTime (normalizedWire k kernel) (encList encEdge)
      (encPair (encList encRow) encNat) := by
  have hq : ComputableInPolyTime (fun a : SignedRow => !(decide (a.2 = 0))) encRow encBool :=
    bool_not.comp (intBin_isZero.comp (snd _ _))
  have hrows := (filter hq).comp (repeatRows_polytime k kernel)
  have hmag : ComputableInPolyTime (Int.natAbs ∘ (Prod.snd : SignedRow → ℤ)) encRow encNat :=
    intBin_natAbs.comp (snd _ _)
  exact hrows.prod (binary_sum.comp ((map hmag).comp hrows))

#print axioms normalizedWire_polytime
#print axioms mem_tuples_iff

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNative
