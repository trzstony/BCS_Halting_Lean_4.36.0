module

public import Papers.LowTotalDegree.TupleComposedBinaryDraw
import Mathlib.Tactic

/-! Canonical flat coefficient packets for the composed answer reduction.
The field is never encoded by an arithmetic table. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Finset

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "L" => canonicalFiveLayout m s
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s
local notation "U" => BinaryWord (Fin k)
local notation "Q" => FiveQuestion L U X Y Bits
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)

/-- Field coefficients flattened in row-major order, copying exactly `ne` bits. -/
def binaryCoefficientPacket {n e : ℕ} (v : Fin n → Vector (ZMod 2) e) : List (ZMod 2) :=
  List.ofFn (fun i : Fin (n * e) =>
    let p := finProdFinEquiv.symm i
    (v p.1).get p.2)

@[simp] theorem binaryCoefficientPacket_length {n e : ℕ} (v : Fin n → Vector (ZMod 2) e) :
    (binaryCoefficientPacket v).length = n * e := by simp [binaryCoefficientPacket]

/-- Require the full fixed width; neither truncation nor padding accepts a packet. -/
def parseBinaryFixed (n : ℕ) (l : List (ZMod 2)) : Option (Fin n → ZMod 2) :=
  if hl : l.length = n then some (fun i => l[i.val]'(hl ▸ i.isLt)) else none

@[simp] theorem parseBinaryFixed_ofFn {n : ℕ} (f : Fin n → ZMod 2) :
    parseBinaryFixed n (List.ofFn f) = some f := by
  simp only [parseBinaryFixed, List.length_ofFn, dite_true]
  congr 1
  funext i
  simp

theorem parseBinaryFixed_eq_some_iff {n : ℕ} (l : List (ZMod 2)) (f : Fin n → ZMod 2) :
    parseBinaryFixed n l = some f ↔ l = List.ofFn f := by
  constructor
  · intro hl
    unfold parseBinaryFixed at hl
    split at hl
    · rename_i he
      have hh := Option.some.inj hl
      apply List.ext_getElem (by simpa only [List.length_ofFn] using he)
      intro j hj hj'
      simpa only [List.getElem_ofFn] using congrFun hh ⟨j, he ▸ hj⟩
    · contradiction
  · rintro rfl
    exact parseBinaryFixed_ofFn f

/-- Inverse row-major view once the packet width has been checked. -/
def unpackBinaryCoefficients {n e : ℕ} (f : Fin (n * e) → ZMod 2) :
    Fin n → Vector (ZMod 2) e :=
  fun i => Vector.ofFn (fun j => f (finProdFinEquiv (i,j)))

/-- Total flat parser for rectangular coefficient arrays. -/
def parseBinaryCoefficientPacket (n e : ℕ) (l : List (ZMod 2)) :
    Option (Fin n → Vector (ZMod 2) e) :=
  (parseBinaryFixed (n * e) l).map unpackBinaryCoefficients

@[simp] theorem parseBinaryCoefficientPacket_encode {n e : ℕ}
    (v : Fin n → Vector (ZMod 2) e) :
    parseBinaryCoefficientPacket n e (binaryCoefficientPacket v) = some v := by
  simp only [parseBinaryCoefficientPacket, binaryCoefficientPacket, parseBinaryFixed_ofFn,
    Option.map_some]
  congr 1
  funext i
  apply Vector.ext
  intro j hj
  simp [unpackBinaryCoefficients]
  rfl

theorem binaryCoefficientPacket_unpack {n e : ℕ} (f : Fin (n * e) → ZMod 2) :
    binaryCoefficientPacket (unpackBinaryCoefficients f) = List.ofFn f := by
  unfold binaryCoefficientPacket
  congr 1
  funext i
  let r := finProdFinEquiv.symm i
  let g (j : Fin e) := f (finProdFinEquiv (r.1,j))
  change (Vector.ofFn g).get r.2 = f i
  have he : (Vector.ofFn g).get r.2 = g r.2 := Vector.getElem_ofFn r.2.isLt
  rw [he]
  exact congrArg f (finProdFinEquiv.apply_symm_apply i)

/-- Successful parsing is exactly the graph of the canonical encoder. -/
theorem parseBinaryCoefficientPacket_eq_some_iff {n e : ℕ} (l : List (ZMod 2))
    (v : Fin n → Vector (ZMod 2) e) :
    parseBinaryCoefficientPacket n e l = some v ↔ l = binaryCoefficientPacket v := by
  constructor
  · intro hl
    rcases hp : parseBinaryFixed (n * e) l with _ | f
    · simp [parseBinaryCoefficientPacket, hp] at hl
    · have he : unpackBinaryCoefficients f = v :=
        Option.some.inj (by simpa only [parseBinaryCoefficientPacket, hp, Option.map_some] using hl)
      rw [← he, binaryCoefficientPacket_unpack]
      exact (parseBinaryFixed_eq_some_iff l f).mp hp
  · rintro rfl
    exact parseBinaryCoefficientPacket_encode v

/-- The literal question tags. The suffix address length is fixed by the tag,
so the original question's own encoding is preserved in its prediction branch. -/
def binaryAlicePacket (encode₁ : X → List (ZMod 2)) (encode₂ : Y → List (ZMod 2)) :
    Q → List (ZMod 2)
  | .line u v r =>
    List.ofFn (eightTagBits 0) ++ List.ofFn u ++
      binaryCoefficientPacket v ++ binaryCoefficientPacket r
  | .left x y => List.ofFn (eightTagBits 1) ++ encode₁ x ++ binaryCoefficientPacket y
  | .right y z => List.ofFn (eightTagBits 2) ++ encode₂ y ++ binaryCoefficientPacket z
  | .auxiliary i u a =>
    List.ofFn (eightTagBits (predictionTag i)) ++ List.ofFn u ++ binaryCoefficientPacket a
  | .dummy t => List.ofFn (eightTagBits t)

def binaryBobPacket (u : U) (z : Pt) : List (ZMod 2) :=
  List.ofFn u ++ binaryCoefficientPacket z

theorem binaryBobPacket_length (u : U) (z : Pt) :
    (binaryBobPacket u z).length = k + h * E := by simp [binaryBobPacket]

/-- No field arithmetic or source question is concealed in the output size. -/
theorem binaryAlicePacket_length_le
    (encode₁ : X → List (ZMod 2)) (encode₂ : Y → List (ZMod 2)) (V : ℕ)
    (h₁ : ∀ x : X, (encode₁ x).length ≤ V) (h₂ : ∀ y : Y, (encode₂ y).length ≤ V)
    (q : Q) :
    (binaryAlicePacket encode₁ encode₂ q).length ≤ 3 + k + V + 2 * h * E := by
  have hm (i : Fin 5) : m i ≤ h := by
    unfold wireCount
    exact (single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)).trans (by omega)
  have hE (i : Fin 5) : m i * E ≤ h * E := Nat.mul_le_mul_right E (hm i)
  have hlen (i : Fin 5) (y : Fin ((L).width i) → Bits) :
      (binaryCoefficientPacket y).length = m i * E :=
    binaryCoefficientPacket_length y
  rw [Nat.mul_assoc]
  cases q with
  | line => simp only [binaryAlicePacket, List.length_append, List.length_ofFn,
      binaryCoefficientPacket_length]; omega
  | left x y =>
    simp only [binaryAlicePacket, List.length_append, List.length_ofFn,
      hlen]
    have h₀ := h₁ x
    have ha := hE 0
    omega
  | right x y =>
    simp only [binaryAlicePacket, List.length_append, List.length_ofFn,
      hlen]
    have h₀ := h₂ x
    have ha := hE 1
    omega
  | auxiliary i u y =>
    simp only [binaryAlicePacket, List.length_append, List.length_ofFn,
      hlen]
    have ha := hE i
    omega
  | dummy => simp only [binaryAlicePacket, List.length_ofFn]; omega

/-- Split the exact seed prefix from Bob's field-valued point. Both widths
are checked, so extra padding is malformed. -/
def parseBinaryBobPacket (l : List (ZMod 2)) : Option (U × Pt) := do
  let u ← parseBinaryFixed k (l.take k)
  let z ← parseBinaryCoefficientPacket h E (l.drop k)
  pure (u,z)

@[simp] theorem parseBinaryBobPacket_encode (u : U) (z : Pt) :
    parseBinaryBobPacket (m := m) (s := s) (k := k) (binaryBobPacket u z) = some (u,z) := by
  unfold parseBinaryBobPacket binaryBobPacket
  rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  simp

/-- The address width is public. A source-question parser sees exactly
the prefix, and the final field block is checked at its complete width. -/
def parseBinaryAddress {T : Type} (parse : List (ZMod 2) → Option T) (i : Fin 5)
    (l : List (ZMod 2)) : Option (T × (Fin ((L).width i) → Bits)) := do
  let n := l.length - (L).width i * E
  let p ← parse (l.take n)
  let z ← parseBinaryCoefficientPacket ((L).width i) E (l.drop n)
  pure (p,z)

theorem parseBinaryAddress_encode {T : Type} (parse : List (ZMod 2) → Option T) (i : Fin 5)
    (p : T) (l : List (ZMod 2)) (z : Fin ((L).width i) → Bits) (hp : parse l = some p) :
    parseBinaryAddress (m := m) (s := s) parse i (l ++ binaryCoefficientPacket z) =
      some (p,z) := by
  unfold parseBinaryAddress
  have hn : (l ++ binaryCoefficientPacket z).length - (L).width i * E = l.length := by
    simp
  simp only [hn, List.take_left, List.drop_left, hp, bind, Option.bind_some,
    parseBinaryCoefficientPacket_encode]
  rfl

def parseBinaryPrediction (left : List (ZMod 2) → Option X)
    (right : List (ZMod 2) → Option Y) (i : Fin 5) (l : List (ZMod 2)) : Option Q :=
  if hi₁ : i = 0 then
    (parseBinaryAddress left i l).map (fun p => .left p.1 (hi₁ ▸ p.2))
  else if hi₂ : i = 1 then
    (parseBinaryAddress right i l).map (fun p => .right p.1 (hi₂ ▸ p.2))
  else (parseBinaryAddress (parseBinaryFixed k) i l).map (fun p => .auxiliary i p.1 p.2)

/-- A syntactically valid tag determines the rest of Alice's question. -/
def parseBinaryAliceBody (left : List (ZMod 2) → Option X)
    (right : List (ZMod 2) → Option Y) (t : Fin 8) (l : List (ZMod 2)) : Option Q :=
  if ht₀ : t = 0 then do
    let (u,v) ← parseBinaryBobPacket (m := m) (s := s) (l.take (k + h * E))
    let r ← parseBinaryCoefficientPacket h E (l.drop (k + h * E))
    pure (.line u v r)
  else if ht : t.val ≤ 5 then
    parseBinaryPrediction left right ⟨t.val - 1, by
      have hne : t.val ≠ 0 := fun he => ht₀ (Fin.ext he)
      omega⟩ l
  else if l = [] then some (.dummy t) else none

private theorem parseBinaryAliceBody_prediction (left : List (ZMod 2) → Option X)
    (right : List (ZMod 2) → Option Y) (i : Fin 5) (l : List (ZMod 2)) :
    parseBinaryAliceBody (m := m) (s := s) (k := k)
      left right (predictionTag i) l = parseBinaryPrediction left right i l := by
  have h₀ : predictionTag i ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    change i.val + 1 = 0 at hv
    omega
  have h₅ : (predictionTag i).val ≤ 5 := by change i.val + 1 ≤ 5; omega
  simp only [parseBinaryAliceBody, dite_eq_right h₀, dite_eq_left h₅]
  congr 1

/-- Parse Alice's packet by reading three bits and then its exact tag-specific body. -/
def parseBinaryAlicePacket (left : List (ZMod 2) → Option X)
    (right : List (ZMod 2) → Option Y) (l : List (ZMod 2)) : Option Q := do
  let t ← parseBinaryFixed 3 (l.take 3)
  parseBinaryAliceBody left right (eightTagBits.symm t) (l.drop 3)

private theorem parseBinaryAlicePacket_tag (left : List (ZMod 2) → Option X)
    (right : List (ZMod 2) → Option Y) (t : Fin 8) (r : List (ZMod 2)) :
    parseBinaryAlicePacket (m := m) (s := s) (k := k) left right
      (List.ofFn (eightTagBits t) ++ r) = parseBinaryAliceBody left right t r := by
  unfold parseBinaryAlicePacket
  rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, parseBinaryFixed_ofFn]
  simp only [bind, Option.bind_some, Equiv.symm_apply_apply]

/-- Tag restrictions on the dependent question constructors. These are
automatically respected by the real question generator. -/
def BinaryAliceTagValid : Q → Prop
  | .auxiliary i _ _ => i ≠ 0 ∧ i ≠ 1
  | .dummy t => 5 < t.val
  | _ => True

theorem fiveAliceQuestion_binaryTagValid [Field Bits]
    (left : U → X) (right : U → Y) (u : U) (z v : Pt) (t : Fin 8) :
    BinaryAliceTagValid (fiveAliceQuestion L left right u z v t) := by
  unfold fiveAliceQuestion
  split
  · trivial
  · split
    · unfold predictionView
      dsimp only
      split
      · trivial
      · split
        · trivial
        · exact ⟨‹_›, ‹_›⟩
    · exact Nat.lt_of_not_ge ‹_›

/-- The left and right source encodings may be variable length; their own
verified parsers are the only hypotheses on the source-question representation. -/
theorem parseBinaryAlicePacket_encode (left : List (ZMod 2) → Option X)
    (right : List (ZMod 2) → Option Y)
    (e₁ : X → List (ZMod 2)) (e₂ : Y → List (ZMod 2))
    (hl : ∀ x, left (e₁ x) = some x) (hr : ∀ y, right (e₂ y) = some y)
    (q : Q) (hq : BinaryAliceTagValid q) :
    parseBinaryAlicePacket left right (binaryAlicePacket e₁ e₂ q) = some q := by
  cases q with
  | line u v r =>
    have hp : binaryAlicePacket e₁ e₂ (.line u v r) =
        List.ofFn (eightTagBits 0) ++ (binaryBobPacket u v ++ binaryCoefficientPacket r) := by
      simp [binaryAlicePacket, binaryBobPacket, List.append_assoc]
    rw [hp, parseBinaryAlicePacket_tag]
    simp only [parseBinaryAliceBody, dite_true]
    rw [List.take_left' (binaryBobPacket_length u v), List.drop_left' (binaryBobPacket_length u v)]
    simp
  | left x y =>
    simp only [binaryAlicePacket, List.append_assoc]
    rw [parseBinaryAlicePacket_tag, show (1 : Fin 8) = predictionTag 0 from rfl,
      parseBinaryAliceBody_prediction]
    simp only [parseBinaryPrediction, dite_true]
    simp only [parseBinaryAddress_encode left 0 x (e₁ x) y (hl x), Option.map_some]
  | right y z =>
    simp only [binaryAlicePacket, List.append_assoc]
    rw [parseBinaryAlicePacket_tag, show (2 : Fin 8) = predictionTag 1 from rfl,
      parseBinaryAliceBody_prediction]
    simp only [parseBinaryPrediction, dite_eq_right (by decide : (1 : Fin 5) ≠ 0), dite_true]
    simp only [parseBinaryAddress_encode right 1 y (e₂ y) z (hr y), Option.map_some]
  | auxiliary i u y =>
    change i ≠ 0 ∧ i ≠ 1 at hq
    simp only [binaryAlicePacket, List.append_assoc]
    rw [parseBinaryAlicePacket_tag, parseBinaryAliceBody_prediction]
    simp only [parseBinaryPrediction, dite_eq_right hq.1, dite_eq_right hq.2]
    simp only [parseBinaryAddress_encode _ i u (List.ofFn u) y (parseBinaryFixed_ofFn u),
      Option.map_some]
  | dummy t =>
    change 5 < t.val at hq
    have hn : t ≠ 0 := by
      intro ht
      subst t
      omega
    simp only [binaryAlicePacket]
    rw [← List.append_nil (List.ofFn (eightTagBits t)), parseBinaryAlicePacket_tag]
    simp only [parseBinaryAliceBody, dite_eq_right hn, dite_eq_right (Nat.not_le_of_gt hq),
      ite_true]

/-- A generated question survives serialization exactly on every branch,
conditional only on the already-given codecs for the two original questions. -/
theorem parseBinaryAlicePacket_actual [Field Bits]
    (left : U → X) (right : U → Y)
    (d₁ : List (ZMod 2) → Option X) (d₂ : List (ZMod 2) → Option Y)
    (e₁ : X → List (ZMod 2)) (e₂ : Y → List (ZMod 2))
    (hl : ∀ x, d₁ (e₁ x) = some x) (hr : ∀ y, d₂ (e₂ y) = some y)
    (u : U) (z v : Pt) (t : Fin 8) :
    let q := fiveAliceQuestion L left right u z v t
    parseBinaryAlicePacket d₁ d₂ (binaryAlicePacket e₁ e₂ q) = some q :=
  parseBinaryAlicePacket_encode d₁ d₂ e₁ e₂ hl hr _
    (fiveAliceQuestion_binaryTagValid left right u z v t)

/-- A two-bit reply format separates lines, one-value predictions and the
dummy. Across line replies the answer-index and coefficient order are fixed. -/
def binaryAliceReplyPacket : Reply → List (ZMod 2)
  | .line c => [0, 0] ++ binaryCoefficientPacket (fun i : Fin ((5 + h) * (4 * h + 1)) =>
      let p := finProdFinEquiv.symm i
      c (finSumFinEquiv.symm p.1) p.2)
  | .predict b => [0, 1] ++ binaryCoefficientPacket (fun _ : Fin 1 => b)
  | .dummy => [1, 0]

def binaryBobReplyPacket (b : Values) : List (ZMod 2) :=
  binaryCoefficientPacket (fun i : Fin (5 + h) => b (finSumFinEquiv.symm i))

theorem binaryBobReplyPacket_length (b : Values) :
    (binaryBobReplyPacket b).length = (h + 5) * E := by
  simp only [binaryBobReplyPacket, binaryCoefficientPacket_length]
  rw [Nat.add_comm]

theorem binaryAliceReplyPacket_length_le (a : Reply) :
    (binaryAliceReplyPacket a).length ≤ 2 + answerWireSymbols h * E := by
  cases a with
  | line =>
    simp only [binaryAliceReplyPacket, List.length_append, List.length_cons, List.length_nil,
      zero_add, binaryCoefficientPacket_length, answerWireSymbols, Nat.add_comm 5]
    omega
  | predict b =>
    simp only [binaryAliceReplyPacket, List.length_append, List.length_cons, List.length_nil,
      zero_add, binaryCoefficientPacket_length, one_mul]
    have h₀ : 0 < answerWireSymbols h := by unfold answerWireSymbols; positivity
    have h₁ : 1 ≤ answerWireSymbols h := by omega
    have h₂ := Nat.mul_le_mul_right E h₁
    omega
  | dummy => simp [binaryAliceReplyPacket]

/-- Invert the canonical indexing of the line payload. -/
def unpackAliceLine {n d e : ℕ} (f : Fin ((5 + n) * (d + 1)) → Vector (ZMod 2) e) :
    (Fin 5 ⊕ Fin n) → Fin (d + 1) → Vector (ZMod 2) e :=
  fun i j => f (finProdFinEquiv (finSumFinEquiv i,j))

/-- The raw two-bit answer tag and length are checked; all malformed strings
take the no-answer branch. -/
def parseBinaryAliceReply (l : List (ZMod 2)) : Option Reply :=
  match l with
  | x :: y :: r =>
    if x = 0 then
      if y = 0 then (parseBinaryCoefficientPacket ((5 + h) * (4 * h + 1)) E r).map
        (fun f => .line (unpackAliceLine f))
      else (parseBinaryCoefficientPacket 1 E r).map (fun f => .predict (f 0))
    else if y = 0 ∧ r = [] then some .dummy else none
  | _ => none

def parseBinaryBobReply (l : List (ZMod 2)) : Option Values :=
  (parseBinaryCoefficientPacket (5 + h) E l).map (fun f i => f (finSumFinEquiv i))

@[simp] theorem parseBinaryAliceReply_encode (a : Reply) :
    parseBinaryAliceReply (binaryAliceReplyPacket a) = some a := by
  cases a with
  | line c =>
    simp only [binaryAliceReplyPacket, List.cons_append, List.nil_append, parseBinaryAliceReply,
      ite_true, parseBinaryCoefficientPacket_encode, Option.map_some]
    congr 2
    funext i j
    simp [unpackAliceLine]
  | predict b =>
    simp [binaryAliceReplyPacket, parseBinaryAliceReply]
  | dummy =>
    simp [binaryAliceReplyPacket, parseBinaryAliceReply]

@[simp] theorem parseBinaryBobReply_encode (b : Values) :
    parseBinaryBobReply (binaryBobReplyPacket b) = some b := by
  simp [parseBinaryBobReply, binaryBobReplyPacket]

private theorem zmod_two_cases (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) b

private theorem packUnpackAliceLine {n d e : ℕ}
    (f : Fin ((5 + n) * (d + 1)) → Vector (ZMod 2) e) :
    (fun i : Fin ((5 + n) * (d + 1)) =>
      let p := finProdFinEquiv.symm i
      unpackAliceLine f (finSumFinEquiv.symm p.1) p.2) = f := by
  funext i
  let p := finProdFinEquiv.symm i
  change f (finProdFinEquiv (finSumFinEquiv (finSumFinEquiv.symm p.1),p.2)) = f i
  rw [Equiv.apply_symm_apply]
  exact congrArg f (finProdFinEquiv.apply_symm_apply i)

/-- No wrong tag, missing coefficient or extra trailing bit can produce
a legal answer: the successful parser is exactly the encoding graph. -/
theorem parseBinaryAliceReply_eq_some_iff (l : List (ZMod 2)) (a : Reply) :
    parseBinaryAliceReply l = some a ↔ l = binaryAliceReplyPacket a := by
  constructor
  · intro hl
    rcases l with _ | ⟨x, _ | ⟨y,r⟩⟩
    · simp [parseBinaryAliceReply] at hl
    · simp [parseBinaryAliceReply] at hl
    rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl
    · cases hp : parseBinaryCoefficientPacket ((5 + h) * (4 * h + 1)) E r with
      | none => simp [parseBinaryAliceReply, hp] at hl
      | some f =>
        have ha : .line (unpackAliceLine f) = a := by simpa [parseBinaryAliceReply, hp] using hl
        subst a
        have he := (parseBinaryCoefficientPacket_eq_some_iff r f).mp hp
        simp only [binaryAliceReplyPacket, List.cons_append, List.nil_append, packUnpackAliceLine]
        rw [he]
    · cases hp : parseBinaryCoefficientPacket 1 E r with
      | none => simp [parseBinaryAliceReply, hp] at hl
      | some f =>
        have ha : .predict (f 0) = a := by simpa [parseBinaryAliceReply, hp] using hl
        subst a
        have he := (parseBinaryCoefficientPacket_eq_some_iff r f).mp hp
        have hf : (fun _ : Fin 1 => f 0) = f := funext fun j =>
          congrArg f (Subsingleton.elim 0 j)
        simp only [binaryAliceReplyPacket, List.cons_append, List.nil_append, hf]
        rw [he]
    · by_cases he : r = []
      · subst r
        have ha : (FiveAnswer.dummy : Reply) = a := by simpa [parseBinaryAliceReply] using hl
        subst a
        rfl
      · simp [parseBinaryAliceReply, he] at hl
    · simp [parseBinaryAliceReply] at hl
  · rintro rfl
    exact parseBinaryAliceReply_encode a

theorem parseBinaryBobReply_eq_some_iff (l : List (ZMod 2)) (b : Values) :
    parseBinaryBobReply l = some b ↔ l = binaryBobReplyPacket b := by
  constructor
  · intro hl
    cases hp : parseBinaryCoefficientPacket (5 + h) E l with
    | none => simp [parseBinaryBobReply, hp] at hl
    | some f =>
      have hb : (fun i => f (finSumFinEquiv i)) = b := by simpa [parseBinaryBobReply, hp] using hl
      subst b
      simp only [binaryBobReplyPacket, Equiv.apply_symm_apply]
      exact (parseBinaryCoefficientPacket_eq_some_iff l f).mp hp
  · rintro rfl
    exact parseBinaryBobReply_encode b

/-- The actual composed decision is a total function of flat answer bits.
Bad format is rejection even in branches not comparing the two answers. -/
def chargedBinaryAcceptOnPackets (W : BinaryDrawSource m s k X Y)
    (w : BinaryWord (FiveSeedIndex (Fin k) (Fin E) h))
    (alice bob : List (ZMod 2)) : Bool :=
  match (parseBinaryAliceReply (m := m) (s := s) alice,
      parseBinaryBobReply (m := m) (s := s) bob) with
  | (some a, some b) => ((chargedBinaryDraw W w a b).1.map (fun r => r.2.2)).getD false
  | _ => false

theorem chargedBinaryAcceptOnPackets_encode (W : BinaryDrawSource m s k X Y)
    (w : BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)) (a : Reply) (b : Values) :
    chargedBinaryAcceptOnPackets W w (binaryAliceReplyPacket a) (binaryBobReplyPacket b) =
      ((chargedBinaryDraw W w a b).1.map (fun r => r.2.2)).getD false := by
  simp [chargedBinaryAcceptOnPackets]

/-- Neither an incorrect tag nor a noncanonical length can reach verification. -/
theorem chargedBinaryAcceptOnPackets_malformed (W : BinaryDrawSource m s k X Y)
    (w : BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)) (alice bob : List (ZMod 2))
    (hbad : (¬∃ a : Reply, alice = binaryAliceReplyPacket a) ∨
      (¬∃ b : Values, bob = binaryBobReplyPacket b)) :
    chargedBinaryAcceptOnPackets W w alice bob = false := by
  rcases hbad with ha | hb
  · cases hp : parseBinaryAliceReply (m := m) (s := s) alice with
    | none => simp [chargedBinaryAcceptOnPackets, hp]
    | some a => exact (ha ⟨a, (parseBinaryAliceReply_eq_some_iff alice a).mp hp⟩).elim
  · cases hp : parseBinaryBobReply (m := m) (s := s) bob with
    | none =>
      cases hpa : parseBinaryAliceReply (m := m) (s := s) alice <;>
        simp [chargedBinaryAcceptOnPackets, hpa, hp]
    | some b => exact (hb ⟨b, (parseBinaryBobReply_eq_some_iff bob b).mp hp⟩).elim

end Papers.LowTotalDegree.Tuple
