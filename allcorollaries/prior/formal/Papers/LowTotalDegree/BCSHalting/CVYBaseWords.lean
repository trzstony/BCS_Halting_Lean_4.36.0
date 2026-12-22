module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseGeometry
public import Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk
import Mathlib.Tactic

/-! Exact word forms in the CVY four-experiment base presentation.
Words are temporarily written on ambient binary vectors; zero is encoded
as the empty word, never as a generator. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset
open CVYFullWordWalk (Word Letter eval invWord)

variable {k : ℕ}

abbrev BaseWord (k : ℕ) := Word (Binary k)

/-- Signed letters whose vector is zero contribute the empty word. -/
def vectorLetter (v : Binary k) (inverse : Bool) : BaseWord k :=
  if v = 0 then [] else [(v, inverse)]

theorem vectorLetter_length (v : Binary k) (b : Bool) : (vectorLetter v b).length ≤ 1 := by
  unfold vectorLetter
  split <;> simp

theorem vectorLetter_sound {G : Type} [Group G] (U : Binary k → G) (h0 : U 0 = 1)
    (v : Binary k) (b : Bool) :
    eval U (vectorLetter v b) = if b then (U v)⁻¹ else U v := by
  by_cases hv : v = 0
  · subst v
    simp [vectorLetter, h0]
  · simp [vectorLetter, hv, eval, CVYFullWordWalk.signed]

def parityWord (l₀ l₁ r₀ r₁ : Binary k) : BaseWord k :=
  vectorLetter l₁ true ++ vectorLetter l₀ false ++ vectorLetter r₀ true ++ vectorLetter r₁ false

def additionWord (a b c : Binary k) : BaseWord k :=
  vectorLetter a false ++ vectorLetter b false ++ vectorLetter c true

def prefixWord (v : Binary k) (i : Fin k) : BaseWord k :=
  additionWord (prefixVector v i.val) (standard i) (prefixVector v (i.val + 1))

def splitWord (v : Binary k) (i : Fin k) : BaseWord k :=
  additionWord (standard i) (v + standard i) v

def squareWord (v : Binary k) : BaseWord k :=
  vectorLetter v false ++ vectorLetter v false

def commutatorWord (a b : Binary k) : BaseWord k :=
  vectorLetter a false ++ vectorLetter b false ++ vectorLetter a true ++ vectorLetter b true

theorem additionWord_length (a b c : Binary k) : (additionWord a b c).length ≤ 3 := by
  simp only [additionWord, List.length_append]
  have h₁ := vectorLetter_length a false
  have h₂ := vectorLetter_length b false
  have h₃ := vectorLetter_length c true
  omega

theorem parityWord_length (a b c d : Binary k) : (parityWord a b c d).length ≤ 4 := by
  simp only [parityWord, List.length_append]
  have h₁ := vectorLetter_length b true
  have h₂ := vectorLetter_length a false
  have h₃ := vectorLetter_length c true
  have h₄ := vectorLetter_length d false
  omega

theorem squareWord_length (a : Binary k) : (squareWord a).length ≤ 2 := by
  simp only [squareWord, List.length_append]
  have h := vectorLetter_length a false
  omega

theorem commutatorWord_length (a b : Binary k) : (commutatorWord a b).length ≤ 4 := by
  simp only [commutatorWord, List.length_append]
  have h₁ := vectorLetter_length a false
  have h₂ := vectorLetter_length b false
  have h₃ := vectorLetter_length a true
  have h₄ := vectorLetter_length b true
  omega

abbrev label (k : ℕ) : Binary k → Multiplicative (Binary k) := Multiplicative.ofAdd

theorem vector_add_self (v : Binary k) : v + v = 0 := by
  funext i
  exact bit_add_self (v i)

theorem baseLabel_inv (v : Binary k) : (label k v)⁻¹ = label k v := by
  change Multiplicative.ofAdd (-v) = Multiplicative.ofAdd v
  congr 1
  exact neg_eq_of_add_eq_zero_left (vector_add_self v)

theorem parityWord_trivial (l₀ l₁ r₀ r₁ : Binary k) (h : l₀ + l₁ = r₀ + r₁) :
    eval (label k) (parityWord l₀ l₁ r₀ r₁) = 1 := by
  have hl : label k 0 = 1 := rfl
  simp only [parityWord, CVYFullWordWalk.eval_append, vectorLetter_sound _ hl,
    ite_true, baseLabel_inv]
  change l₁ + l₀ + r₀ + r₁ = 0
  rw [add_comm l₁, add_assoc (l₀ + l₁), h, vector_add_self]

theorem additionWord_trivial {a b c : Binary k} (hc : a + b = c) :
    eval (label k) (additionWord a b c) = 1 := by
  have hl : label k 0 = 1 := rfl
  simp only [additionWord, CVYFullWordWalk.eval_append, vectorLetter_sound _ hl, ite_true,
    baseLabel_inv]
  change a + b + c = 0
  rw [hc, vector_add_self]

theorem prefixWord_trivial (v : Binary k) {i : Fin k} (hi : i ∈ support v) :
    eval (label k) (prefixWord v i) = 1 :=
  additionWord_trivial (prefix_step_nonzero v i hi).symm

theorem splitWord_trivial (v : Binary k) (i : Fin k) :
    eval (label k) (splitWord v i) = 1 := by
  apply additionWord_trivial
  rw [← add_assoc, add_comm (standard i) v, add_assoc, vector_add_self, add_zero]

theorem squareWord_trivial (v : Binary k) : eval (label k) (squareWord v) = 1 := by
  have hl : label k 0 = 1 := rfl
  simp only [squareWord, CVYFullWordWalk.eval_append, vectorLetter_sound _ hl]
  exact vector_add_self v

theorem commutatorWord_trivial (a b : Binary k) : eval (label k) (commutatorWord a b) = 1 := by
  have hl : label k 0 = 1 := rfl
  simp only [commutatorWord, CVYFullWordWalk.eval_append, vectorLetter_sound _ hl,
    ite_true, baseLabel_inv]
  change a + b + a + b = 0
  rw [add_assoc (a + b), add_add_add_comm, vector_add_self, vector_add_self, zero_add]

/-- Distinct prefix equations, counted independently of the later choice J. -/
def prefixRelators (initial : Finset (Binary k)) : Finset (BaseWord k) :=
  initial.biUnion fun v => (support v).image (prefixWord v)

/-- All splits at weight h, with duplicate words identified. -/
def splitRelators (h : ℕ) : Finset (BaseWord k) :=
  (univ.filter fun v : Binary k => weight v = h).biUnion fun v =>
    (support v).image (splitWord v)

def relationSet (initial : Finset (Binary k)) (J : ℕ) (parity : Finset (BaseWord k)) :
    Finset (BaseWord k) :=
  parity ∪ prefixRelators initial ∪
    ((Icc 2 (min J k)).biUnion splitRelators) ∪
    ((baseGenerators initial J).image squareWord) ∪
    (((baseGenerators initial J) ×ˢ (baseGenerators initial J)).image
      fun a => commutatorWord a.1 a.2)

theorem relationSet_length (initial : Finset (Binary k)) (J : ℕ) (parity : Finset (BaseWord k))
    (h : ∀ r ∈ parity, r.length ≤ 4) {r : BaseWord k} (hr : r ∈ relationSet initial J parity) :
    r.length ≤ 4 := by
  simp only [relationSet, mem_union] at hr
  rcases hr with ((((hp | he) | hs) | hsq) | hc)
  · exact h r hp
  · obtain ⟨v, _, h₁⟩ := mem_biUnion.mp he
    obtain ⟨i, _, rfl⟩ := mem_image.mp h₁
    exact (additionWord_length ..).trans (by decide)
  · obtain ⟨w, _, h₁⟩ := mem_biUnion.mp hs
    obtain ⟨v, _, h₂⟩ := mem_biUnion.mp h₁
    obtain ⟨i, _, rfl⟩ := mem_image.mp h₂
    exact (additionWord_length ..).trans (by decide)
  · obtain ⟨v, _, rfl⟩ := mem_image.mp hsq
    exact (squareWord_length _).trans (by decide)
  · obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hc
    exact commutatorWord_length a b

theorem relationSet_trivial (initial : Finset (Binary k)) (J : ℕ) (parity : Finset (BaseWord k))
    (h : ∀ r ∈ parity, eval (label k) r = 1) {r : BaseWord k}
    (hr : r ∈ relationSet initial J parity) : eval (label k) r = 1 := by
  simp only [relationSet, mem_union] at hr
  rcases hr with ((((hp | he) | hs) | hsq) | hc)
  · exact h r hp
  · obtain ⟨v, _, h₁⟩ := mem_biUnion.mp he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h₁
    exact prefixWord_trivial v hi
  · obtain ⟨w, _, h₁⟩ := mem_biUnion.mp hs
    obtain ⟨v, _, h₂⟩ := mem_biUnion.mp h₁
    obtain ⟨i, _, rfl⟩ := mem_image.mp h₂
    exact splitWord_trivial v i
  · obtain ⟨v, _, rfl⟩ := mem_image.mp hsq
    exact squareWord_trivial v
  · obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hc
    exact commutatorWord_trivial a b

end Papers.LowTotalDegree.BCSHalting.CVYBase
