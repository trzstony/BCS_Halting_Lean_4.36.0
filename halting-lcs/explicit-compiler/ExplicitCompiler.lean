import Std

/-! Executable row duplication and the final comparison table for
`Halting-LCS.tex`. This file checks the arithmetical resource bounds;
it neither assumes nor proves the analytic soundness of the games. -/

namespace HaltingLCS.ExplicitCompiler

/-- A rational weight written as a binary numerator and denominator. -/
structure Weight where
  num : Nat
  den : Nat
  deriving Repr

/-- Exact ceiling of `n` divided by `d` when `d > 0`. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

theorem ceilDiv_mul_bounds {n d : Nat} (hd : 0 < d) :
    n ≤ d * ceilDiv n d ∧ d * ceilDiv n d ≤ n + d - 1 := by
  let a := n + d - 1
  have h := Nat.div_add_mod a d
  have hm := Nat.mod_lt a hd
  unfold ceilDiv
  change n ≤ d * (a / d) ∧ d * (a / d) ≤ a
  dsimp [a] at *
  omega

theorem ceilDiv_le_iff {n d c : Nat} (hd : 0 < d) :
    ceilDiv n d ≤ c ↔ n ≤ d * c := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

def copies (n : Nat) (p : Weight) : Nat := ceilDiv (n * p.num) p.den

/-- Common denominators can be used in proofs without being computed by
the algorithm. The hypothesis is the cross-multiplied equality
`p.num / p.den = q / D`. -/
theorem commonDen_copies_bounds {n D q : Nat} {p : Weight}
    (hp : 0 < p.den) (h : D * p.num = p.den * q) :
    n * q ≤ D * copies n p ∧ D * copies n p ≤ n * q + D := by
  obtain ⟨hlo, hhi⟩ := ceilDiv_mul_bounds (n := n * p.num) hp
  unfold copies
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      p.den * (n * q) = n * (p.den * q) := by ac_rfl
      _ = D * (n * p.num) := by rw [← h]; ac_rfl
      _ ≤ D * (p.den * ceilDiv (n * p.num) p.den) := Nat.mul_le_mul_left D hlo
      _ = p.den * (D * ceilDiv (n * p.num) p.den) := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      p.den * (D * ceilDiv (n * p.num) p.den) =
          D * (p.den * ceilDiv (n * p.num) p.den) := by ac_rfl
      _ ≤ D * (n * p.num + p.den) := Nat.mul_le_mul_left D (by omega)
      _ = p.den * (n * q + D) := by
        rw [Nat.mul_add, Nat.mul_add]
        congr 1
        · calc
            D * (n * p.num) = n * (D * p.num) := by ac_rfl
            _ = p.den * (n * q) := by rw [h]; ac_rfl
        · ac_rfl

/-- Enumerate literal copies; no product or least common multiple of
denominators is part of the executable definition. -/
def uniformize {α : Type} (rows : List (α × Weight)) : List α :=
  rows.flatMap fun (r, p) => List.replicate (copies rows.length p) r

theorem uniformize_length {α : Type} (rows : List (α × Weight)) :
    (uniformize rows).length = (rows.map fun z => copies rows.length z.2).sum := by
  simp [uniformize, List.length_flatMap]

private theorem bounds_sum (n D : Nat) (ps : List (Weight × Nat))
    (hp : ∀ z ∈ ps, 0 < z.1.den ∧ D * z.1.num = z.1.den * z.2) :
    let qs := (ps.map Prod.snd).sum
    let ms := (ps.map fun z => copies n z.1).sum
    n * qs ≤ D * ms ∧ D * ms ≤ n * qs + D * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨ha, hb⟩ := hp p List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := commonDen_copies_bounds (n := n) ha hb
    obtain ⟨h₃, h₄⟩ := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    omega

/-- If the input weights sum to one, there are between N and 2N row
occurrences after ceiling rounding.  The list carries numerators over a
common denominator only as proof data, not as executable multiplicities. -/
theorem total_copies_bounds (D : Nat) (ps : List (Weight × Nat))
    (hD : 0 < D) (hsum : (ps.map Prod.snd).sum = D)
    (hp : ∀ z ∈ ps, 0 < z.1.den ∧ D * z.1.num = z.1.den * z.2) :
    let n := ps.length
    let m := (ps.map fun z => copies n z.1).sum
    n ≤ m ∧ m ≤ 2 * n := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := bounds_sum ps.length D ps hp
  rw [hsum, Nat.mul_comm ps.length D] at h₁ h₂
  constructor
  · exact Nat.le_of_mul_le_mul_left h₁ hD
  · apply Nat.le_of_mul_le_mul_left _ hD
    rw [show (2 : Nat) = 1 + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    exact h₂

/-- The bounds apply to the executable list itself. `q` is used only
in these proof premises; `uniformize` never sees it. -/
theorem uniformize_length_bounds {α : Type} (rows : List (α × Weight))
    (D : Nat) (q : Weight → Nat) (hD : 0 < D)
    (hsum : (rows.map (q ∘ Prod.snd)).sum = D)
    (hp : ∀ z ∈ rows, 0 < z.2.den ∧ D * z.2.num = z.2.den * q z.2) :
    rows.length ≤ (uniformize rows).length ∧
      (uniformize rows).length ≤ 2 * rows.length := by
  let ps : List (Weight × Nat) := rows.map (fun z => (z.2, q z.2))
  have h : ∀ z ∈ ps, 0 < z.1.den ∧ D * z.1.num = z.1.den * z.2 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact hp w hw
  have ht := total_copies_bounds D ps hD (by simpa [ps, Function.comp_def] using hsum) h
  simpa [ps, uniformize_length, Function.comp_def] using ht

/-- Cross-multiplied one-half domination: m is the actual total number
of copies and q/D is the original row mass. -/
theorem half_mass_dominated {m n D q : Nat} {p : Weight}
    (hm : m ≤ 2 * n) (hp : 0 < p.den) (h : D * p.num = p.den * q) :
    m * q ≤ 2 * D * copies n p := by
  have hlo := (commonDen_copies_bounds (n := n) hp h).1
  calc
    m * q ≤ (2 * n) * q := Nat.mul_le_mul_right q hm
    _ = 2 * (n * q) := by rw [Nat.mul_assoc]
    _ ≤ 2 * (D * copies n p) := Nat.mul_le_mul_left 2 hlo
    _ = 2 * D * copies n p := by rw [Nat.mul_assoc]

/-- All k-tuples over an m-symbol alphabet, in deterministic lexicographic
order. Each element is an occurrence, so coincident rows are never merged. -/
def tuples (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range m).flatMap fun i => (tuples m k).map (i :: ·)

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (h : ∀ a ∈ xs, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Nat.add_mul, Nat.add_comm]

theorem tuples_length (m k : Nat) : (tuples m k).length = m ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples, length_flatMap_const _ _ (m ^ k) (by intro a _; simp [ih]),
      List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_tuples_iff {m k : Nat} {xs : List Nat} :
    xs ∈ tuples m k ↔ xs.length = k ∧ ∀ i ∈ xs, i < m := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [tuples]
  | succ k ih =>
    cases xs with
    | nil => simp [tuples, List.mem_flatMap, List.mem_map]
    | cons a xs =>
      constructor
      · intro h
        obtain ⟨i, hi, hmap⟩ := List.mem_flatMap.mp h
        obtain ⟨v, hv, he⟩ := List.mem_map.mp hmap
        cases he
        obtain ⟨hlen, hm⟩ := ih.mp hv
        refine ⟨by simp [hlen], ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact List.mem_range.mp hi
        · exact hm j hj
      · rintro ⟨hlen, hm⟩
        apply List.mem_flatMap.mpr
        refine ⟨a, List.mem_range.mpr (hm a List.mem_cons_self), List.mem_map.mpr ?_⟩
        refine ⟨xs, ih.mpr ⟨by simpa using hlen, ?_⟩, rfl⟩
        exact fun j hj => hm j (List.mem_cons_of_mem _ hj)

/-- Explicit names have separate constructors for the three mask families.
Question tuples name actual row occurrences on Alice's side and actual
variables (not slot indices) on Bob's side. -/
inductive Name where
  | x (question : List Nat) (mask : Nat)
  | d (question : List Nat) (mask : Nat)
  | y (question : List Nat) (mask : Nat)
  deriving Repr, DecidableEq

structure BaseRow where
  a : Nat
  b : Nat
  c : Nat
  rhs : Bool
  deriving Repr, Inhabited, DecidableEq

structure FinalRow where
  a : Name
  b : Name
  c : Name
  rhs : Bool
  deriving Repr, DecidableEq

def boardVar (r : BaseRow) (slot : Nat) : Nat :=
  if slot = 0 then r.a else if slot = 1 then r.b else r.c

/-- The two-bit contribution of the slot to the transpose mask, for an
included bit of the right-hand mask. The third bit is the parity bit. -/
def transposePiece (slot : Nat) : Nat :=
  if slot = 0 then 1 else if slot = 1 then 2 else 3

def transposeMask (f : List Nat) (s : Nat) : Nat :=
  match f with
  | [] => 0
  | i :: is =>
    (if s.testBit 0 then transposePiece (i % 3) else 0) + 4 * transposeMask is (s / 2)

theorem transposeMask_lt (inc : List Nat) (s : Nat) :
    transposeMask inc s < 2 ^ (2 * inc.length) := by
  induction inc generalizing s with
  | nil => simp [transposeMask]
  | cons i is ih =>
    have h := ih (s / 2)
    have hp : (if s.testBit 0 then transposePiece (i % 3) else 0) < 4 := by
      unfold transposePiece
      repeat (first | decide | split)
    rw [transposeMask, List.length_cons, Nat.mul_succ, Nat.pow_add]
    change (if s.testBit 0 then transposePiece (i % 3) else 0) +
        4 * transposeMask is (s / 2) < 2 ^ (2 * is.length) * 4
    omega

def offsetParity (base : Array BaseRow) (f : List Nat) (s : Nat) : Bool :=
  match f with
  | [] => false
  | i :: is =>
    Bool.xor (s.testBit 0 && i % 3 == 2 && (base.getD (i / 3) default).rhs)
      (offsetParity base is (s / 2))

/-- Incidence `i` is row `i/3` and slot `i%3`. All uses of `getD`
in `emit` have indices within the base array. -/
def comparisonRow (base : Array BaseRow) (inc : List Nat) (h s : Nat) : FinalRow :=
  let aq := inc.map fun i => i / 3
  let bq := inc.map fun i => boardVar (base.getD (i / 3) default) (i % 3)
  ⟨.x aq h, .d aq (h.xor (transposeMask inc s)), .y bq s, offsetParity base inc s⟩

def emit (base : Array BaseRow) (k : Nat) : List FinalRow :=
  (tuples (3 * base.size) k).flatMap fun inc =>
    (List.range (2 ^ (2 * k))).flatMap fun h =>
      (List.range (2 ^ k)).map (comparisonRow base inc h)

/-- Dot product of the lowest two bits. The two free answer bits of a
base row occupy one base-four digit. -/
def lowDot (h a : Nat) : Bool :=
  (h.testBit 0 && a.testBit 0) ^^ (h.testBit 1 && a.testBit 1)

def leftParity : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, h, a => lowDot h a ^^ leftParity k (h / 4) (a / 4)

/-- Read the variable asked for from the two free row answer bits. -/
def slotValue (slot : Nat) (rhs bit₀ bit₁ : Bool) : Bool :=
  if slot = 0 then bit₀ else if slot = 1 then bit₁ else bit₀ ^^ bit₁ ^^ rhs

def projectedParity (base : Array BaseRow) : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | i :: is, s, a =>
    let rhs := (base.getD (i / 3) default).rhs
    (s.testBit 0 && slotValue (i % 3) rhs (a.testBit 0) (a.testBit 1)) ^^
      projectedParity base is (s / 2) (a / 4)

private theorem lowDot_xor (h q a : Nat) :
    lowDot (h ^^^ q) a = (lowDot h a ^^ lowDot q a) := by
  simp only [lowDot, Nat.testBit_xor, Bool.and_xor_distrib_right, Bool.xor_assoc,
    Bool.xor_left_comm]

private theorem lowDot_add_four (p q a : Nat) :
    lowDot (p + 4 * q) a = lowDot p a := by
  have bit₀ : (p + 4 * q).testBit 0 = p.testBit 0 := by
    have h : (p + 4 * q) % 2 = p % 2 := by omega
    simp [Nat.testBit_zero, h]
  have bit₁ : (p + 4 * q).testBit 1 = p.testBit 1 := by
    have h : ((p + 4 * q) / 2) % 2 = (p / 2) % 2 := by omega
    simp [Nat.testBit_add_one, Nat.testBit_zero, h]
  simp only [lowDot, bit₀, bit₁]

private theorem transposeMask_cons_div_four (i s : Nat) (is : List Nat) :
    transposeMask (i :: is) s / 4 = transposeMask is (s / 2) := by
  rw [transposeMask]
  have hp : (if s.testBit 0 then transposePiece (i % 3) else 0) < 4 := by
    unfold transposePiece
    repeat (first | decide | split)
  omega

private theorem lowDot_choice (slot : Nat) (u rhs : Bool) (a : Nat) (hs : slot < 3) :
    (lowDot (if u then transposePiece slot else 0) a ^^
      (u && slotValue slot rhs (a.testBit 0) (a.testBit 1))) =
      (u && (slot == 2) && rhs) := by
  have alt : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
  rcases alt with rfl | rfl | rfl <;>
    cases u <;> cases rhs <;> cases h₀ : a.testBit 0 <;> cases h₁ : a.testBit 1 <;>
    simp [lowDot, transposePiece, slotValue, h₀, h₁] <;> decide

private theorem xor_head (a b c d e f : Bool) :
    ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) := by
  simp only [Bool.xor_left_comm, Bool.xor_comm]

/-- Exact row parity for projected answers, including the affine offset,
under the emitter's executable mask and right-hand-side encoding. -/
theorem emitted_parity_identity (base : Array BaseRow) (inc : List Nat) (h s a : Nat) :
    (leftParity inc.length h a ^^
      leftParity inc.length ((comparisonRow base inc h s).b |> fun
        | .d _ mask => mask
        | _ => 0) a ^^
      projectedParity base inc s a) = (comparisonRow base inc h s).rhs := by
  change (leftParity inc.length h a ^^
    leftParity inc.length (h ^^^ transposeMask inc s) a ^^
    projectedParity base inc s a) = offsetParity base inc s
  induction inc generalizing h s a with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons, leftParity, projectedParity, offsetParity]
    rw [xor_head, show (h ^^^ transposeMask (i :: is) s) / 4 =
      (h / 4) ^^^ (transposeMask (i :: is) s / 4) from Nat.xor_div_two_pow (n := 2),
      transposeMask_cons_div_four, ih]
    congr 1
    rw [lowDot_xor, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor,
      transposeMask, lowDot_add_four]
    exact lowDot_choice (i % 3) (s.testBit 0) _ a (Nat.mod_lt _ (by decide))

theorem comparisonRow_distinct (base : Array BaseRow) (inc : List Nat) (h s : Nat) :
    let row := comparisonRow base inc h s
    row.a ≠ row.b ∧ row.a ≠ row.c ∧ row.b ≠ row.c := by
  simp [comparisonRow, reduceCtorEq]

theorem mem_emit_iff {base : Array BaseRow} {k : Nat} {r : FinalRow} :
    r ∈ emit base k ↔
      ∃ inc h s, inc.length = k ∧ (∀ i ∈ inc, i < 3 * base.size) ∧
        h < 2 ^ (2 * k) ∧ s < 2 ^ k ∧ comparisonRow base inc h s = r := by
  simp only [emit, List.mem_flatMap, List.mem_map, List.mem_range, mem_tuples_iff]
  constructor
  · rintro ⟨inc, ⟨hlen, hi⟩, h, hh, s, hs, hr⟩
    exact ⟨inc, h, s, hlen, hi, hh, hs, hr⟩
  · rintro ⟨inc, h, s, hlen, hi, hh, hs, hr⟩
    exact ⟨inc, ⟨hlen, hi⟩, h, hh, s, hs, hr⟩

theorem incidence_in_range {base : Array BaseRow} {k : Nat} {inc : List Nat}
    (h : inc ∈ tuples (3 * base.size) k) (i : Nat) (hi : i ∈ inc) :
    i / 3 < base.size ∧ i % 3 < 3 := by
  obtain ⟨_, hb⟩ := mem_tuples_iff.mp h
  exact ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using hb i hi),
    Nat.mod_lt _ (by decide)⟩

theorem comparisonRow_masks {inc : List Nat} {h s k : Nat} (hlen : inc.length = k)
    (hh : h < 2 ^ (2 * k)) : h.xor (transposeMask inc s) < 2 ^ (2 * k) := by
  apply Nat.xor_lt_two_pow hh
  simpa [hlen] using transposeMask_lt inc s

def BaseRow.Distinct (r : BaseRow) : Prop :=
  r.a ≠ r.b ∧ r.a ≠ r.c ∧ r.b ≠ r.c

private theorem boardVar_slot_injective (r : BaseRow) (hr : r.Distinct) {i j : Nat}
    (hi : i < 3) (hj : j < 3) (he : boardVar r i = boardVar r j) : i = j := by
  obtain ⟨hab, hac, hbc⟩ := hr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    simp [boardVar, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] at he ⊢

private theorem incidence_questions_injective (base : Array BaseRow)
    (hbase : ∀ j : Nat, j < base.size → (base.getD j default).Distinct)
    {inc inc' : List Nat} (hin : ∀ i ∈ inc, i < 3 * base.size)
    (hrow : inc.map (fun i => i / 3) = inc'.map (fun i => i / 3))
    (hvar : inc.map (fun i => boardVar (base.getD (i / 3) default) (i % 3)) =
      inc'.map (fun i => boardVar (base.getD (i / 3) default) (i % 3))) : inc = inc' := by
  induction inc generalizing inc' with
  | nil => cases inc' <;> simp_all
  | cons i is ih =>
    cases inc' with
    | nil => simp at hrow
    | cons j js =>
      simp only [List.map_cons, List.cons.injEq] at hrow hvar
      have hidx := hin i List.mem_cons_self
      have hdiv : i / 3 < base.size :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using hidx)
      have hv : boardVar (base.getD (i / 3) default) (i % 3) =
          boardVar (base.getD (i / 3) default) (j % 3) := by
        rw [hrow.1]
        simpa only [hrow.1] using hvar.1
      have hm := boardVar_slot_injective _ (hbase _ hdiv) (Nat.mod_lt i (by decide))
        (Nat.mod_lt j (by decide)) hv
      simp only [List.cons.injEq]
      exact ⟨by omega,
        ih (fun x hx => hin x (List.mem_cons_of_mem _ hx)) hrow.2 hvar.2⟩

/-- The visible row determines the incidence tuple and both independent
masks. Even repeated base rows retain different Alice occurrence names. -/
theorem comparisonRow_data_injective (base : Array BaseRow)
    (hbase : ∀ j : Nat, j < base.size → (base.getD j default).Distinct)
    {inc inc' : List Nat} {h s h' s' : Nat}
    (hin : ∀ i ∈ inc, i < 3 * base.size)
    (he : comparisonRow base inc h s = comparisonRow base inc' h' s') :
    inc = inc' ∧ h = h' ∧ s = s' := by
  have hx := congrArg FinalRow.a he
  have hy := congrArg FinalRow.c he
  simp only [comparisonRow, Name.x.injEq, Name.y.injEq] at hx hy
  exact ⟨incidence_questions_injective base hbase hin hx.1 hy.1, hx.2, hy.2⟩

theorem emit_length (base : Array BaseRow) (k : Nat) :
    (emit base k).length = (24 * base.size) ^ k := by
  unfold emit
  rw [length_flatMap_const _ _ ((2 ^ (2 * k)) * 2 ^ k)]
  · rw [tuples_length, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1
    omega
  · intro inc _
    rw [length_flatMap_const _ _ (2 ^ k) (by intro h _; simp), List.length_range]

/-- Explicit polynomial row-count transfer for every fixed repetition
count.  This is an output-size theorem, not a Turing-time claim. -/
theorem emit_length_polynomial {base : Array BaseRow} {k C d n : Nat}
    (h : base.size ≤ C * (n + 1) ^ d) :
    (emit base k).length ≤ (24 * C) ^ k * (n + 1) ^ (d * k) := by
  rw [emit_length]
  calc
    (24 * base.size) ^ k ≤ (24 * (C * (n + 1) ^ d)) ^ k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
    _ = (24 * C) ^ k * (n + 1) ^ (d * k) := by
      rw [← Nat.mul_assoc, Nat.mul_pow, Nat.pow_mul]

-- Small executable regression fixtures. The proof of the general
-- theorems does not depend on these closed calculations.
example : uniformize [(10, ⟨1, 3⟩), (20, ⟨1, 2⟩), (30, ⟨1, 6⟩)] =
    [10, 20, 20, 30] := by decide

example : comparisonRow #[⟨42, 9, 7, true⟩] [0, 2] 3 3 =
    ⟨.x [0, 0] 3, .d [0, 0] 14, .y [42, 7] 3, true⟩ := by decide

end HaltingLCS.ExplicitCompiler

#print axioms HaltingLCS.ExplicitCompiler.uniformize_length_bounds
#print axioms HaltingLCS.ExplicitCompiler.half_mass_dominated
#print axioms HaltingLCS.ExplicitCompiler.emit_length
#print axioms HaltingLCS.ExplicitCompiler.mem_emit_iff
#print axioms HaltingLCS.ExplicitCompiler.comparisonRow_masks
#print axioms HaltingLCS.ExplicitCompiler.ceilDiv_le_iff
#print axioms HaltingLCS.ExplicitCompiler.emit_length_polynomial
#print axioms HaltingLCS.ExplicitCompiler.emitted_parity_identity
#print axioms HaltingLCS.ExplicitCompiler.comparisonRow_data_injective
