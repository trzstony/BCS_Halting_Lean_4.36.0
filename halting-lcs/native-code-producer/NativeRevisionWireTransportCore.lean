import Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness
import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
import Mathlib.Tactic

/-! Exact transfer of group presentations and weighted defect through two
embeddings into a common serialized name alphabet. The active finite
alphabet need not contain dormant semantic names. -/
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace HaltingLCS.NativeRevisionWireTransportCore

open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows (hsDistance)

def rename {X Y : Type} (e : X → Y) (w : Word X) : Word Y :=
  w.map fun p => (e p.1,p.2)

theorem value_rename {X Y G : Type} [Group G] (e : X → Y) (u : Y → G) (w : Word X) :
    value u (rename e w) = value (u ∘ e) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    rw [show rename e ((a,b)::w) = (e a,b)::rename e w from rfl,value_cons,ih,value_cons]
    rfl

def extendAssign {X Y G : Type} [One G] (e : X ↪ Y) (f : X → G) : Y → G := by
  classical
  exact fun y => if h : ∃ x, e x = y then f h.choose else 1

theorem extendAssign_at {X Y G : Type} [One G] (e : X ↪ Y) (f : X → G) (x : X) :
    extendAssign e f (e x) = f x := by
  classical
  have h : ∃ a, e a = e x := ⟨x,rfl⟩
  rw [extendAssign, dite_eq_left h]
  exact congrArg f (e.injective h.choose_spec)

theorem extendAssign_comp {X Y G : Type} [One G] (e : X ↪ Y) (f : X → G) :
    extendAssign e f ∘ e = f := funext (extendAssign_at e f)

variable {I J Z R K : Type} [Fintype R] [Fintype K]
variable (inc : I ↪ Z) (wire : J ↪ Z)
variable (raw : R → Word I) (rm : Word I) (rw : R → ℚ)
variable (sem : K → Word J) (sm : Word J) (sw : K → ℚ)

omit [Fintype R] [Fintype K] in
/-- All equations and the mark are preserved under extension along the
semantic embedding, even if some names never occur in the output. -/
theorem finite_positive
    (support : ∀ i, ∃ a, rename inc (raw i) = rename wire (sem a))
    (marker : rename inc rm = rename wire sm)
    (h : ∃ (G : Type) (_ : Group G) (_ : Finite G) (u : J → G),
      (∀ a, value u (sem a) = 1) ∧ value u sm ≠ 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (u : I → G),
      (∀ i, value u (raw i) = 1) ∧ value u rm ≠ 1 := by
  obtain ⟨G,hG,hF,u,hu,hm⟩ := h
  let : Group G := hG
  let : Finite G := hF
  let F := extendAssign wire u
  refine ⟨G,hG,hF,F ∘ inc,?_,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := support i
    rw [← value_rename inc F (raw i),ha,value_rename,extendAssign_comp]
    exact hu a
  · rw [← value_rename inc F rm,marker,value_rename,extendAssign_comp]
    exact hm

def AssignmentGap {X A : Type} [Fintype A] (rels : A → Word X)
    (mark : Word X) (weight : A → ℚ) (δ : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (u : X → unitary (Matrix D D ℂ)),
    1/2 ≤ hsDistance (value u mark) 1 →
      δ ≤ ∑ i, (weight i : ℝ) * hsDistance (value u (rels i)) 1 ^ 2

/-- Exact negative transfer for any duplicate-containing occurrence law.
The semantic assignment is the extension of an arbitrary actual finite
dimensional unitary assignment, not a specially chosen one. -/
theorem exact_negative (δ : ℝ)
    (marker : rename inc rm = rename wire sm)
    (expectation : ∀ c : Word Z → ℝ,
      (∑ i,(rw i : ℝ) * c (rename inc (raw i))) =
        ∑ a,(sw a : ℝ) * c (rename wire (sem a)))
    (h : AssignmentGap sem sm sw δ) : AssignmentGap raw rm rw δ := by
  intro D _ _ _ u hmark
  let F := extendAssign inc u
  let v := F ∘ wire
  have hm : value v sm = value u rm := by
    rw [← value_rename wire F sm,← marker,value_rename,extendAssign_comp]
  have hg := h v (hm ▸ hmark)
  have he := expectation (fun w => hsDistance (value F w) 1 ^ 2)
  have hleft (i : R) :
      value F (rename inc (raw i)) = value u (raw i) := by
    rw [value_rename,extendAssign_comp]
  have hright (a : K) :
      value F (rename wire (sem a)) = value v (sem a) := by
    exact value_rename wire F (sem a)
  simp_rw [hleft,hright] at he
  exact hg.trans_eq he.symm

end HaltingLCS.NativeRevisionWireTransportCore
end

#print axioms HaltingLCS.NativeRevisionWireTransportCore.finite_positive
#print axioms HaltingLCS.NativeRevisionWireTransportCore.exact_negative
