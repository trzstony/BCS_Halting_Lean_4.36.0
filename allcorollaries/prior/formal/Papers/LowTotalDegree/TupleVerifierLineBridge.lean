module

public import Papers.LowTotalDegree.TupleAnswerVerifier
public import Papers.LowTotalDegree.TupleLineExperiment
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! Connect the actual coefficient-wire line answer to the block lemma's legal
evaluation word, without giving Alice the hidden point. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix EndToEnd Cslib.Quantum StrategyMatrix DiagonalSampling
open scoped ComplexOrder

variable {F U X Y : Type} [Field F] [Fintype F] [DecidableEq F] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)

instance : Fintype (FiveAnswer F h d) :=
  Fintype.ofEquiv (((AnswerIndex h → Fin (d + 1) → F) ⊕ F) ⊕ Unit)
    { toFun := fun t => match t with
        | .inl (.inl c) => .line c
        | .inl (.inr v) => .predict v
        | .inr () => .dummy
      invFun := fun a => match a with
        | .line c => .inl (.inl c)
        | .predict v => .inl (.inr v)
        | .dummy => .inr ()
      left_inv := by rintro ((c | v) | ⟨⟩) <;> rfl
      right_inv := by intro a; cases a <;> rfl }

/-- The phase of a point in the coordinate determined by the raw direction.
Malformed answers are tagged by the zero word. -/
noncomputable def lineWireWord (v : Pt) (a : FiveAnswer F h d) : Pt → Sym :=
  if hv : v = 0 then fun _ _ => 0
  else match a with
    | .line c => fun x i => (polynomialFromWire (c i)).eval
      (x (firstPivot v hv) / v (firstPivot v hv))
    | _ => fun _ _ => 0

/-- Any anchor on the line gives the same visible representative. -/
noncomputable def visibleLineAnchor (S : Finset Pt) (v : Pt) : Pt :=
  if hS : S.Nonempty then
    if hv : v = 0 then 0 else representativeLinear v (firstPivot v hv) hS.choose
  else 0

theorem visibleLineAnchor_eq {S : Finset Pt} {v x : Pt}
    (hv : v ∈ lineDirs S) (hx : x ∈ S) :
    visibleLineAnchor S v =
      if hv' : v = 0 then 0 else representativeLinear v (firstPivot v hv') x := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have hne : v ≠ 0 := ne_of_mem_erase (mem_filter.mp hv).1
  have hvf : v ∈ (univ.erase (0 : Pt)).filter (fun v => line x v = S) :=
    lineDirs_fiber hx ▸ hv
  have he : line x v = S := (mem_filter.mp hvf).2
  have hh : hS.choose ∈ line x v := he.symm ▸ hS.choose_spec
  simp only [visibleLineAnchor, dite_eq_left hS, dite_eq_right hne]
  exact representative_eq_of_mem (firstPivot_nonzero v hne) hh

theorem lineWireWord_legal {S : Finset Pt} {v : Pt} (hv : v ∈ lineDirs S) (a : FiveAnswer F h d) :
    Legal (tupleCode F (AnswerIndex h) h d) S (lineWireWord v a) := by
  classical
  obtain ⟨hv', x, hx, rfl⟩ := mem_filter.mp hv
  have hn : v ≠ 0 := ne_of_mem_erase hv'
  let j := firstPivot v hn
  let b := representativeLinear v j x
  have hj : v j ≠ 0 := firstPivot_nonzero v hn
  have hb : line b v = line x v := line_eq_of_mem (representative_in_line v x j)
  rw [← hb]
  apply (legal_tuple_iff_univariate hn _).mpr
  intro i
  cases a with
  | line c =>
    refine ⟨polynomialFromWire (c i), polynomialFromWire_degree _, fun t => ?_⟩
    simp only [lineWireWord, dite_eq_right hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (polynomialFromWire (c i)).eval ((b j + t * v j) / v j) = _
    rw [show b j = 0 from representative_zero_pivot hj x, zero_add, mul_div_cancel_right₀ _ hj]
  | predict y => exact ⟨0, by simp, fun _ => by simp [lineWireWord, hn]⟩
  | dummy => exact ⟨0, by simp, fun _ => by simp [lineWireWord, hn]⟩

/-- The labeled measurement associated to the actual line question of the game. -/
noncomputable def verifierLinePOVM {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : FiveLayout (Fin h)) (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (u : U) (S : Finset Pt) (v : Pt) : POVM (Pt → Sym) ι :=
  open scoped Classical in
  mapOutcome (lineWireWord v) (M (AliceView.line u v (visibleLineAnchor S v)))

theorem verifierLinePOVM_legal {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : FiveLayout (Fin h)) (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (u : U) (S : Finset Pt) (v : Pt) (hv : v ∈ lineDirs S) (g : Pt → Sym)
    (hg : ¬Legal (tupleCode F (AnswerIndex h) h d) S g) :
    (verifierLinePOVM L M u S v).effect g = 0 := by
  classical
  apply mapOutcome_effect_zero
  intro a he
  exact hg (he ▸ lineWireWord_legal hv a)

/-- The concrete question on a sampled point and nonzero direction equals
the block-level question without referencing that point. -/
theorem verifierLine_question_exact (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (u : U) (z v : Pt) (hv : v ≠ 0) :
    fiveAliceQuestion L L₁ L₂ u z v 0 = AliceView.line u v (visibleLineAnchor (line z v) v) := by
  rw [fiveAliceQuestion_line L L₁ L₂ u z v hv]
  rw [visibleLineAnchor_eq (mem_filter.mpr ⟨mem_erase.mpr ⟨hv, mem_univ _⟩,
    z, mem_line_base z v, rfl⟩) (mem_line_base z v), dite_eq_right hv]

omit [Fintype F] in
/-- If the wire answer passes the line comparison, reading the corresponding
block evaluation at the hidden point agrees with Bob. -/
theorem lineWireWord_matches_of_check (z v : Pt) (hv : v ≠ 0) (a : FiveAnswer F h d) (b : Sym)
    (ha : fiveComparison z v 0 a b) : lineWireWord v a z = b := by
  classical
  cases a with
  | line c =>
    have he (i : AnswerIndex h) :
        (polynomialFromWire (c i)).eval (z (firstPivot v hv) / v (firstPivot v hv)) = b i := by
      have hh : ∀ i, (polynomialFromWire (c i)).eval
          (z (firstPivot v hv) / v (firstPivot v hv)) = b i := by
        simpa [fiveComparison, hv] using ha
      exact hh i
    funext i
    simpa only [lineWireWord, dite_eq_right hv] using he i
  | predict _ => simp [fiveComparison] at ha
  | dummy => simp [fiveComparison] at ha

end Papers.LowTotalDegree.Tuple
