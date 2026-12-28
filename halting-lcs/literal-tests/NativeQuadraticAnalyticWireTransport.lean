import NativeQuadraticAnalyticSeparation
import NativeRevisionGenericBackend
import NativeRevisionWireTransportCore
import Papers.LowTotalDegree.BCSHalting.TracialIndexReindex

/-! Soundness/completeness on the actual finite raw names, even when a
semantic proof-only symbol is dormant. The embedding into the serialized
name type need not land in the finite used-name subtype. Extend
assignments in that larger type, rather than assuming all names occur.
Exact weighted transport is required on every word cost, preserving all
literal row occurrences including duplicates. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
open scoped BigOperators
namespace HaltingLCS.NativeQuadraticAnalytic

open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.DesignatedCorner HaltingLCS.DetectingSupport
open NativeRevisionGenericBackend LocalWeighted
open SlofstraSixRows (hsDistance)
open TracialIndexReindex

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (law : QuadraticLiteralLaw T r hr marks)
variable {I Z R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (inc : I ↪ Z) (wire : JointName law.registry ↪ Z)
variable (rels : R → Word I) (marker : Word I) (ν : R → ℚ)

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

theorem wire_monoidHom_value {S G H : Type} [Group G] [Group H] (f : G →* H)
    (u : S → G) (w : Word S) : value (f ∘ u) w = f (value u w) := by
  induction w with
  | nil => exact f.map_one.symm
  | cons a w ih =>
    rcases a with ⟨s,b⟩
    cases b <;> simp only [value_cons, Bool.false_eq_true, ite_false, ite_true,
      Function.comp_apply,map_mul,map_inv,ih]

/-- The actual row list is supported by the semantic joined presentation;
no bijection of distinct word spellings is asserted. -/
def ExactSupport : Prop :=
  ∀ i, ∃ a : JointTicket law.registry law.bases,
    rename inc (rels i) = rename wire (jointWord law.registry law.bases law.literal a)

def ExactMarker : Prop := rename inc marker = rename wire (jointMarker law)

def ExactMass : Prop :=
  ∀ c : Word Z → ℝ,
    (∑ i, (ν i : ℝ) * c (rename inc (rels i))) =
    ∑ a : JointTicket law.registry law.bases, (jointTicketWeight law.registry law.bases law.rational a : ℝ) *
      c (rename wire (jointWord law.registry law.bases law.literal a))

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] in
theorem raw_positive (hSupport : ExactSupport law inc wire rels)
    (hMarker : ExactMarker law inc wire marker)
    (h : HasDesignatedPeriodicTiling T marks) :
    FiniteSeparation rels marker := by
  exact NativeRevisionWireTransportCore.finite_positive inc wire rels marker
    (jointWord law.registry law.bases law.literal) (jointMarker law)
    hSupport hMarker (quadratic_joint_positive law h)

/-- The joined analytic law carries an absolute mean separation in
arbitrary finite coordinates, by exact unitary reindexing. -/
theorem semantic_negative
    (δ : ℝ)
    (hUniform : ∀ w : QuadraticNonperiodicWitness r hr, δ ≤ markedDefect w)
    (hn : ¬ HasDesignatedPeriodicTiling T marks) :
    NativeRevisionWireTransportCore.AssignmentGap
      (jointWord law.registry law.bases law.literal) (jointMarker law)
      (jointTicketWeight law.registry law.bases law.rational) δ := by
  intro N _ _ _ u hm
  let e := Fintype.equivFin N
  let v := unitaryReindex e ∘ u
  have hMarkV : 1/2 ≤ hsDistance
      (v (.inl (.inr ⟨QuadraticSelected.markerPair r hr,law.markIndex⟩))) 1 := by
    change 1/2 ≤ hsDistance
      (unitaryReindex e (u (.inl (.inr ⟨QuadraticSelected.markerPair r hr,law.markIndex⟩)))) 1
    rw [← map_one (unitaryReindex e),hsDistance_reindex,← jointMarker_value law u]
    exact hm
  let w : QuadraticNonperiodicWitness r hr :=
    ⟨T,marks,hn,⟨law,Fintype.card N,Fintype.card_pos,v,hMarkV⟩⟩
  have h := hUniform w
  have hWord (a : JointTicket law.registry law.bases) :
      jointWordDefect law.registry v (jointWord law.registry law.bases law.literal a) =
      hsDistance (value u (jointWord law.registry law.bases law.literal a)) 1 ^ 2 := by
    unfold jointWordDefect
    change CVYBase.hsSq ((value v (jointWord law.registry law.bases law.literal a)).val -
      (1 : unitary (Matrix (Fin (Fintype.card N)) (Fin (Fintype.card N)) ℂ)).val) =
      hsDistance (value u (jointWord law.registry law.bases law.literal a)) 1 ^ 2
    rw [← roundDistance_sq_eq]
    change hsDistance (value (unitaryReindex e ∘ u) _) 1 ^ 2 =
      hsDistance (value u _) 1 ^ 2
    rw [wire_monoidHom_value,← map_one (unitaryReindex e),hsDistance_reindex]
  change δ ≤ ∑ a, (jointTicketWeight law.registry law.bases law.rational a : ℝ) *
    jointWordDefect law.registry v (jointWord law.registry law.bases law.literal a) at h
  simp_rw [hWord] at h
  exact h

omit [Fintype I] [DecidableEq I] [DecidableEq R] in
/-- Transport the actual quadratic source mean-defect gap to the
serialized occurrence law in every nonempty finite dimension. -/
theorem raw_negative_all
    (δ : ℝ)
    (hUniform : ∀ w : QuadraticNonperiodicWitness r hr, δ ≤ markedDefect w)
    (hMarker : ExactMarker law inc wire marker)
    (hMass : ExactMass law inc wire rels ν)
    (hn : ¬ HasDesignatedPeriodicTiling T marks) :
    NativeRevisionWireTransportCore.AssignmentGap rels marker ν δ :=
  NativeRevisionWireTransportCore.exact_negative inc wire rels marker ν
    (jointWord law.registry law.bases law.literal) (jointMarker law)
    (jointTicketWeight law.registry law.bases law.rational) δ hMarker hMass
    (semantic_negative law δ hUniform hn)

omit [Fintype I] [DecidableEq I] [DecidableEq R] in
/-- Specialize the full finite-dimensional gap to the finite subsets
of Fin m used by the verified local weighted compiler. -/
theorem raw_negative
    (δ : ℝ)
    (hUniform : ∀ w : QuadraticNonperiodicWitness r hr, δ ≤ markedDefect w)
    (hMarker : ExactMarker law inc wire marker)
    (hMass : ExactMass law inc wire rels ν)
    (hn : ¬ HasDesignatedPeriodicTiling T marks) :
    MeanSeparation rels marker ν δ := by
  have h : NativeRevisionWireTransportCore.AssignmentGap rels marker ν δ :=
    raw_negative_all law inc wire rels marker ν δ hUniform hMarker hMass hn
  intro m S hS f hf
  let : Nonempty S := by
    obtain ⟨i,hi⟩ := hS
    exact ⟨⟨i,hi⟩⟩
  exact h (D := S) f hf

end
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.raw_positive
#print axioms HaltingLCS.NativeQuadraticAnalytic.raw_negative_all
#print axioms HaltingLCS.NativeQuadraticAnalytic.raw_negative
