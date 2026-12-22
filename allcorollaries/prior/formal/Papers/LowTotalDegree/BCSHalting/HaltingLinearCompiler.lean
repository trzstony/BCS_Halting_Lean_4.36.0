module

public import Papers.LowTotalDegree.BCSHalting.HaltingInvolutions
public import Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation
public import Papers.LowTotalDegree.BCSHalting.HaltingConjugacyWords
public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraAttainment
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic

/-! The first base-game compiler stage, after replacing general generators
by pairs of involutions and adjoining the distinguished word commutator.
All cross-commutators are genuine binary rows. Long conjugations are
expanded into one conjugation per letter, with both endpoints identified
with the indicated d variable. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler

open Equiv Equiv.Perm Finset Matrix HaltingInvolutions HaltingConjugacyWords
open HaltingMarkerRepresentation BaseGame BaseSlofstraCompiler BaseSlofstraForward
open QuantumParallelRepetition

variable {I K Q : Type} (rels : K → List I)

inductive Var (I K : Type) (rels : K → List I)
  | x : I → Var I K rels
  | y : I → Var I K rels
  | b : I → I → Var I K rels
  | s : Var I K rels
  | d : Bool → Var I K rels
  | z : I → Var I K rels
  | mid : (r : K) → Bool → Fin ((rels r).length + 1) → Var I K rels
  | t : Var I K rels
  | jprime : Var I K rels
  deriving DecidableEq, Fintype

abbrev Row (I : Type) := (I × I) ⊕ Unit
abbrev ConjIdx (rels : K → List I) := I ⊕ ((I × Bool) ⊕ ((Σ r, Bool × Fin (rels r).length) ⊕ Unit))

def rowLayout [DecidableEq I] [DecidableEq K] (j : I) : Layout (Row I) (Var I K rels) where
  support := Sum.elim (fun ij => {Var.x ij.1, Var.y ij.2, Var.b ij.1 ij.2})
    (fun _ => {Var.x j, Var.jprime})
  rhs := Sum.elim (fun _ => false) (fun _ => true)
  nonempty := by rintro (ij | _); exacts [⟨Var.x ij.1, by simp⟩, ⟨Var.x j, by simp⟩]

def midVar (r : K) (b : Bool) (i : Fin ((rels r).length + 1)) : Var I K rels :=
  if i.val = 0 ∨ i.val = (rels r).length then .d b else .mid r b i

def conjugacy (j : I) : ConjIdx rels → Conjugacy (Var I K rels)
  | .inl i => ⟨.s, .x i, .y i⟩
  | .inr (.inl (i, true)) => ⟨.d true, .x i, .z i⟩
  | .inr (.inl (i, false)) => ⟨.d false, .z i, .b i i⟩
  | .inr (.inr (.inl ⟨r, b, i⟩)) =>
    ⟨.x ((rels r).get i), midVar rels r b i.succ, midVar rels r b i.castSucc⟩
  | .inr (.inr (.inr _)) => ⟨.t, .x j, .jprime⟩

section Permutations

variable [Group Q]

abbrev WitnessGroup (Q : Type) := Perm (Q × Q)

def firstHom : Q →* WitnessGroup Q where
  toFun := leftFirst
  map_one' := by
    apply Equiv.ext
    intro x
    change (1 * x.1, x.2) = x
    rw [one_mul]
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change ((g * h) * x.1, x.2) = (g * (h * x.1), x.2)
    rw [mul_assoc]

def secondHom : Q →* WitnessGroup Q where
  toFun := leftSecond
  map_one' := by
    apply Equiv.ext
    intro x
    change (x.1, 1 * x.2) = x
    rw [one_mul]
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change (x.1, (g * h) * x.2) = (x.1, g * (h * x.2))
    rw [mul_assoc]

theorem firstHom_ne_one {g : Q} (h : g ≠ 1) : firstHom g ≠ 1 := by
  intro e
  have e' := congrArg (fun p : WitnessGroup Q => (p (1, 1)).1) e
  change g * 1 = 1 at e'
  rw [mul_one] at e'
  exact h e'

private theorem eval_map {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : I → G) (w : List I) : eval (fun i => f (x i)) w = f (eval x w) := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

def twice (d₁ d₂ : WitnessGroup Q) (b : Bool) : WitnessGroup Q := if b then d₂ else d₁

private theorem inv_of_square {G : Type*} [Group G] {x : G} (hx : x * x = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right hx

private theorem square_of_map {G H : Type*} [Group G] [Monoid H] (f : G →* H) {x : G}
    (h : x * x = 1) : f x * f x = 1 := by
  rw [← map_mul, h, map_one]

private theorem conj_square {G : Type*} [Group G] (g : G) {x : G} (h : x * x = 1) :
    (g * x * g⁻¹) * (g * x * g⁻¹) = 1 := by
  calc
    _ = g * (x * x) * g⁻¹ := by group
    _ = 1 := by rw [h, mul_one, mul_inv_cancel]

def permVal (x : I → Q) (d₁ d₂ : WitnessGroup Q) : Var I K rels → WitnessGroup Q
  | .x i => firstHom (x i)
  | .y i => secondHom (x i)
  | .b i k => firstHom (x i) * secondHom (x k)
  | .s => flipRegisters
  | .d b => twice d₁ d₂ b
  | .z i => d₂ * firstHom (x i) * d₂⁻¹
  | .mid r b i =>
    let a := eval (fun l => firstHom (x l)) ((rels r).drop i.val)
    a * twice d₁ d₂ b * a⁻¹
  | .t => 1
  | .jprime => 1

theorem permVal_square (x : I → Q) (hInv : ∀ i, x i * x i = 1)
    {d₁ d₂ : WitnessGroup Q} (h₁ : d₁ * d₁ = 1) (h₂ : d₂ * d₂ = 1)
    (v : Var I K rels) : permVal rels x d₁ d₂ v * permVal rels x d₁ d₂ v = 1 := by
  have hd (b : Bool) : twice d₁ d₂ b * twice d₁ d₂ b = 1 := by
    cases b <;> assumption
  cases v with
  | x i => exact square_of_map firstHom (hInv i)
  | y i => exact square_of_map secondHom (hInv i)
  | b i k =>
    change (firstHom (x i) * secondHom (x k)) * (firstHom (x i) * secondHom (x k)) = 1
    have hc : Commute (firstHom (x i)) (secondHom (x k)) :=
      leftFirst_leftSecond_commute (x i) (x k)
    rw [hc.symm.mul_mul_mul_comm,
      square_of_map firstHom (hInv i), square_of_map secondHom (hInv k), one_mul]
  | s => exact flipRegisters_square
  | d b => exact hd b
  | z i => exact conj_square d₂ (square_of_map firstHom (hInv i))
  | mid r b i => exact conj_square _ (hd b)
  | t => exact one_mul _
  | jprime => exact one_mul _

private theorem midVar_eval (x : I → Q) (hRel : ∀ r, eval x (rels r) = 1)
    (d₁ d₂ : WitnessGroup Q) (r : K) (b : Bool) (i : Fin ((rels r).length + 1)) :
    permVal rels x d₁ d₂ (midVar rels r b i) =
      let a := eval (fun l => firstHom (x l)) ((rels r).drop i.val)
      a * twice d₁ d₂ b * a⁻¹ := by
  unfold midVar
  split
  · rename_i he
    rcases he with he | he
    · change twice d₁ d₂ b = _
      simp only [he, List.drop_zero, eval_map firstHom, hRel, map_one, one_mul, inv_one, mul_one]
    · change twice d₁ d₂ b = _
      simp only [he, List.drop_length, eval_nil, one_mul, inv_one, mul_one]
  · rfl

/-- All pre-marker conjugacies hold for the two-register finite permutation model. -/
theorem permVal_conjugacies (x : I → Q) (hInv : ∀ i, x i * x i = 1)
    (hRel : ∀ r, eval x (rels r) = 1) {d₁ d₂ : WitnessGroup Q}
    (h₁ : d₁ * d₁ = 1) (h₂ : d₂ * d₂ = 1) (hD : d₁ * d₂ = twist)
    (j : I) (k : I ⊕ ((I × Bool) ⊕ (Σ r, Bool × Fin (rels r).length))) :
    let idx : ConjIdx rels := match k with
      | .inl i => .inl i
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr i) => .inr (.inr (.inl i))
    (conjugacy rels j idx).Holds (permVal rels x d₁ d₂) := by
  rcases k with i | ⟨i, b⟩ | ⟨r, b, i⟩
  · exact flipRegisters_conj (x i)
  · cases b
    · change d₁ * (d₂ * firstHom (x i) * d₂⁻¹) * d₁ = firstHom (x i) * secondHom (x i)
      nth_rw 2 [← inv_of_square h₁]
      have hh : d₁ * (d₂ * firstHom (x i) * d₂⁻¹) * d₁⁻¹ =
          (d₁ * d₂) * firstHom (x i) * (d₁ * d₂)⁻¹ := by group
      rw [hh, hD]
      exact twist_conj (x i)
    · change d₂ * firstHom (x i) * d₂ = d₂ * firstHom (x i) * d₂⁻¹
      rw [inv_of_square h₂]
  · change firstHom (x ((rels r).get i)) *
        permVal rels x d₁ d₂ (midVar rels r b i.succ) * firstHom (x ((rels r).get i)) =
      permVal rels x d₁ d₂ (midVar rels r b i.castSucc)
    rw [midVar_eval rels x hRel, midVar_eval rels x hRel]
    dsimp only [Fin.val_succ, Fin.val_castSucc]
    rw [List.drop_eq_getElem_cons i.isLt, eval_cons]
    simp only [List.get_eq_getElem]
    have hg : (firstHom (x (rels r)[i.val]))⁻¹ = firstHom (x (rels r)[i.val]) :=
      inv_of_square (square_of_map firstHom (hInv _))
    nth_rw 2 [← hg]
    group

end Permutations

end Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
