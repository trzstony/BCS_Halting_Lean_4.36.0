module

public import Papers.LowTotalDegree.BCSHalting.MatrixGroupWords
public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicAlgebra
import Mathlib.Tactic

/-! Concrete ordinary group words for the four machine relations and the
marked central entry. The letters are the two elementary diagonal blocks
with coefficients 1,x,y,z, and unit entries in the two off-diagonal blocks. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineWitness

open MatrixGroupWords FiniteMatrixSpecialization HaltingGroupWitness
open FourRelatorCompiler TableauPeriodicAlgebra RelatorExpr Turing

abbrev Coefficient := Fin 4
abbrev OffDiagonal (r : ℕ) := {p : Fin r × Fin r // p.1 ≠ p.2}
abbrev Letter (n : ℕ) := (OffDiagonal (n + 3) × Coefficient) ⊕
  ((OffDiagonal 4 × Coefficient) ⊕ ((Fin (n + 3) × Fin 4) ⊕ Fin 4))
instance offDiagonalDecidableEq (r : ℕ) : DecidableEq (OffDiagonal r) :=
  inferInstanceAs (DecidableEq {p : Fin r × Fin r // p.1 ≠ p.2})

instance offDiagonalFintype (r : ℕ) : Fintype (OffDiagonal r) :=
  inferInstanceAs (Fintype {p : Fin r × Fin r // p.1 ≠ p.2})

instance offDiagonalEncodable (r : ℕ) : Encodable (OffDiagonal r) :=
  inferInstanceAs (Encodable {p : Fin r × Fin r // p.1 ≠ p.2})

instance letterDecidableEq (n : ℕ) : DecidableEq (Letter n) :=
  inferInstanceAs (DecidableEq ((OffDiagonal (n + 3) × Coefficient) ⊕
    ((OffDiagonal 4 × Coefficient) ⊕ ((Fin (n + 3) × Fin 4) ⊕ Fin 4))))

instance letterFintype (n : ℕ) : Fintype (Letter n) :=
  inferInstanceAs (Fintype ((OffDiagonal (n + 3) × Coefficient) ⊕
    ((OffDiagonal 4 × Coefficient) ⊕ ((Fin (n + 3) × Fin 4) ⊕ Fin 4))))

instance letterEncodable (n : ℕ) : Encodable (Letter n) :=
  inferInstanceAs (Encodable ((OffDiagonal (n + 3) × Coefficient) ⊕
    ((OffDiagonal 4 × Coefficient) ⊕ ((Fin (n + 3) × Fin 4) ⊕ Fin 4))))

abbrev Index (n : ℕ) := Fin (n + 8)
abbrev A := FreeAlgebra (ZMod 2) Generator

def variableIndex : Generator → Coefficient
  | .x => 1
  | .y => 2
  | .z => 3

def coeff {R : Type} [Ring R] (v : Generator → R) (d : Coefficient) : R :=
  ![1, v .x, v .y, v .z] d

@[simp] theorem coeff_one {R : Type} [Ring R] (v : Generator → R) : coeff v 0 = 1 := rfl

@[simp] theorem coeff_var {R : Type} [Ring R] (v : Generator → R) (g : Generator) :
    coeff v (variableIndex g) = v g := by cases g <;> rfl

def top (n : ℕ) : Fin (n + 3) ↪ Index n :=
  ⟨fun i => ⟨i, by have h := i.isLt; omega⟩, by
    intro i j h
    apply Fin.ext
    exact congrArg (fun t : Index n => t.val) h⟩

def middle (n : ℕ) : Fin 4 ↪ Index n :=
  ⟨fun i => ⟨n + 3 + i, by have h := i.isLt; omega⟩, fun _ _ h => Fin.ext
    (Nat.add_left_cancel (congrArg Fin.val h))⟩

def last (n : ℕ) : Index n := Fin.last (n + 7)

theorem top_ne_middle (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) : top n i ≠ middle n j := by
  intro h
  have hh := congrArg Fin.val h
  have hi := i.isLt
  change i.val = n + 3 + j.val at hh
  omega

theorem middle_ne_last (n : ℕ) (j : Fin 4) : middle n j ≠ last n := by
  intro h
  have hh := congrArg Fin.val h
  have hj := j.isLt
  change n + 3 + j.val = n + 7 at hh
  omega

theorem top_ne_last (n : ℕ) (i : Fin (n + 3)) : top n i ≠ last n := by
  intro h
  have hh := congrArg Fin.val h
  have hi := i.isLt
  change i.val = n + 7 at hh
  omega

def topThree (n : ℕ) : Fin 3 ↪ Fin (n + 3) :=
  ⟨fun i => ⟨i, by have h := i.isLt; omega⟩, by
    intro i j h
    apply Fin.ext
    exact congrArg (fun t : Fin (n + 3) => t.val) h⟩

def middleThree : Fin 3 ↪ Fin 4 :=
  ⟨fun i => ⟨i, by have h := i.isLt; omega⟩, by
    intro i j h
    apply Fin.ext
    exact congrArg (fun t : Fin 4 => t.val) h⟩

def topLetter (n : ℕ) (i j : Fin 3) (hij : i ≠ j) (s : Coefficient) : Letter n :=
  .inl (⟨(topThree n i, topThree n j), (topThree n).injective.ne hij⟩, s)

def midLetter (n : ℕ) (i j : Fin 3) (hij : i ≠ j) (s : Coefficient) : Letter n :=
  .inr (.inl (⟨(middleThree i, middleThree j), middleThree.injective.ne hij⟩, s))

def bLetter (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) : Letter n := .inr (.inr (.inl (i, j)))
def vLetter (n : ℕ) (j : Fin 4) : Letter n := .inr (.inr (.inr j))

noncomputable def letterValue (n : ℕ) {R : Type} [Ring R] (v : Generator → R) :
    Letter n → (Matrix (Index n) (Index n) R)ˣ
  | .inl (p, s) =>
    transvectionUnit (top n p.val.1) (top n p.val.2) ((top n).injective.ne p.property)
      (coeff v s)
  | .inr (.inl (p, s)) =>
    transvectionUnit (middle n p.val.1) (middle n p.val.2)
      ((middle n).injective.ne p.property) (coeff v s)
  | .inr (.inr (.inl (i, j))) =>
    transvectionUnit (top n i) (middle n j) (top_ne_middle n i j) 1
  | .inr (.inr (.inr j)) =>
    transvectionUnit (middle n j) (last n) (middle_ne_last n j) 1

/-- Word for the entry (top row 1, top column 2), in one-based manuscript indexing. -/
def killWord (n : ℕ) (p : RelatorExpr Generator) : Word (Letter n) :=
  expressionWord (fun i j h => topLetter n i j h 0)
    (fun i j h g => topLetter n i j h (variableIndex g)) p 0 1 (by decide)

def middleWord (n : ℕ) (p : RelatorExpr Generator) : Word (Letter n) :=
  expressionWord (fun i j h => midLetter n i j h 0)
    (fun i j h g => midLetter n i j h (variableIndex g)) p 0 1 (by decide)

def centralWord (n : ℕ) (p : RelatorExpr Generator) : Word (Letter n) :=
  wordComm (wordComm [(bLetter n (topThree n 0) 0, false)] (middleWord n p))
    [(vLetter n 1, false)]

theorem value_killWord (n : ℕ) {R : Type} [Ring R] (v : Generator → R)
    (p : RelatorExpr Generator) :
    value (letterValue n v) (killWord n p) =
      transvectionUnit (top n (topThree n 0)) (top n (topThree n 1))
        ((topThree n |>.trans (top n)).injective.ne (by decide)) (eval v p) := by
  apply value_expressionWord ((topThree n).trans (top n))
  · intro i j h; rfl
  · intro i j h g
    change
      transvectionUnit _ _ ((topThree n |>.trans (top n)).injective.ne h)
        (coeff v (variableIndex g)) = _
    rw [coeff_var]

theorem value_middleWord (n : ℕ) {R : Type} [Ring R] (v : Generator → R)
    (p : RelatorExpr Generator) :
    value (letterValue n v) (middleWord n p) =
      transvectionUnit (middle n 0) (middle n 1)
        ((middle n).injective.ne (by decide)) (eval v p) := by
  apply value_expressionWord (middleThree.trans (middle n))
  · intro i j h; rfl
  · intro i j h g
    change
      transvectionUnit _ _ ((middleThree.trans (middle n)).injective.ne h)
        (coeff v (variableIndex g)) = _
    rw [coeff_var]

theorem value_centralWord (n : ℕ) {R : Type} [Ring R] (v : Generator → R)
    (p : RelatorExpr Generator) :
    value (letterValue n v) (centralWord n p) =
      transvectionUnit (top n (topThree n 0)) (last n) (top_ne_last n _) (eval v p) := by
  let i := top n (topThree n 0)
  let j := middle n 0
  let k := middle n 1
  let l := last n
  let a : R := eval v p
  have hb : letterValue n v (bLetter n (topThree n 0) 0) =
      transvectionUnit i j (top_ne_middle n _ _) 1 := rfl
  have hv : letterValue n v (vLetter n 1) =
      transvectionUnit k l (middle_ne_last n _) 1 := rfl
  simp only [centralWord, value_wordComm, value_letter, value_middleWord, hb, hv]
  rw [transvection_comm (top_ne_middle n _ _) ((middle n).injective.ne (by decide))
    (top_ne_middle n _ _), one_mul,
    transvection_comm (top_ne_middle n _ _) (middle_ne_last n _) (top_ne_last n _),
    mul_one]

/-- Specialization preserves every generator and hence every finite identity word. -/
theorem specialize_letterValue (n : ℕ) {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (v : Generator → R) (s : Letter n) :
    specialize f (letterValue n v s) = letterValue n (fun g => f (v g)) s := by
  have hcoeff (t : Coefficient) :
      f (coeff v t) = coeff (fun g => f (v g)) t := by
    fin_cases t <;> simp [coeff]
  rcases s with ⟨p, t⟩ | ⟨p, t⟩ | ⟨i, j⟩ | j <;>
    simp [letterValue, specialize_transvection, hcoeff]

theorem specialize_value (n : ℕ) {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (v : Generator → R) (u : Word (Letter n)) :
    specialize f (value (letterValue n v) u) = value (letterValue n (fun g => f (v g))) u := by
  induction u with
  | nil => simp
  | cons a u h =>
    obtain ⟨s, b⟩ := a
    cases b <;> simp [h, specialize_letterValue]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

def markedWord (n : ℕ) : Word (Letter n) := centralWord n witness

def machineRelators (n : ℕ) {K : Type} (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) : K ⊕ Fin 4 → Word (Letter n)
  | .inl k => checks k
  | .inr i => killWord n (equationsOf M input i)

theorem marked_sq (n : ℕ) {R : Type} [Ring R] [Algebra (ZMod 2) R] (v : Generator → R) :
    value (letterValue n v) (markedWord n) * value (letterValue n v) (markedWord n) = 1 := by
  rw [markedWord, value_centralWord]
  apply transvectionUnit_involutory
  have h : (2 : R) = 0 := by
    change (2 : ℕ) = (0 : R)
    rw [← map_natCast (algebraMap (ZMod 2) R), ZMod.natCast_self, map_zero]
  rw [← two_mul, h, zero_mul]

private theorem true_checks_specialize (n : ℕ) {R : Type} [Ring R]
    [Algebra (ZMod 2) R] (v : Generator → R) (u : Word (Letter n))
    (hu : value (letterValue n (FreeAlgebra.ι (ZMod 2))) u = 1) :
    value (letterValue n v) u = 1 := by
  let φ : A →ₐ[ZMod 2] R := FreeAlgebra.lift (ZMod 2) v
  have hv : (fun g => φ (FreeAlgebra.ι (ZMod 2) g)) = v :=
    funext (FreeAlgebra.lift_ι_apply v)
  have h := specialize_value n φ.toRingHom (FreeAlgebra.ι (ZMod 2)) u
  change _ = value (letterValue n (fun g => φ (FreeAlgebra.ι (ZMod 2) g))) u at h
  rw [hu, map_one, hv] at h
  exact h.symm

private theorem exact_letters (n : ℕ) {K R : Type} [Ring R] [Algebra (ZMod 2) R]
    (v : Generator → R) (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hChecks : ∀ k, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks k) = 1)
    (hR : ∀ i, eval v (equationsOf M input i) = 0) :
    ∀ k, value (letterValue n v) (machineRelators n checks M input k) = 1 := by
  rintro (k | i)
  · exact true_checks_specialize n v (checks k) (hChecks k)
  · change value (letterValue n v) (killWord n (equationsOf M input i)) = 1
    rw [value_killWord, hR i]
    exact transvectionUnit_zero (((topThree n).trans (top n)).injective.ne (by decide))

theorem marked_ne (n : ℕ) {R : Type} [Ring R] (v : Generator → R)
    (hw : eval v witness ≠ 0) : value (letterValue n v) (markedWord n) ≠ 1 := by
  rw [markedWord, value_centralWord]
  exact transvection_ne_one _ hw

/-- The carrier of the finite witness is provided in this pinned representation
of matrix units, not chosen from an abstract completion. -/
theorem halts_finite_matrix_witness (n : ℕ) {K : Type} (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hChecks : ∀ k, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks k) = 1)
    (hhalt : (TM0.eval M input).Dom) :
    ∃ (R : Type) (_ : Ring R) (_ : Finite R) (v : Generator → R),
      (∀ k, value (letterValue n v) (machineRelators n checks M input k) = 1) ∧
        value (letterValue n v) (markedWord n) ≠ 1 ∧
          value (letterValue n v) (markedWord n) * value (letterValue n v) (markedWord n) = 1 := by
  obtain ⟨R, hRing, _, hFinite, v, hw, hR⟩ := (halts_iff_finite_equation_model M input).1 hhalt
  exact ⟨R, hRing, hFinite, v, exact_letters n v checks M input hChecks hR,
    marked_ne n v hw, marked_sq n v⟩

theorem finite_matrix_units (n : ℕ) (R : Type) [Ring R] [Finite R] :
    Finite (Matrix (Index n) (Index n) R)ˣ := by
  exact Finite.of_injective (fun u : (Matrix (Index n) (Index n) R)ˣ => u.val)
    Units.val_injective

end Papers.LowTotalDegree.BCSHalting.MatrixMachineWitness
