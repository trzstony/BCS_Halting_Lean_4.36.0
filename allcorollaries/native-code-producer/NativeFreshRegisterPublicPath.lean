import NativeFreshRegisterGlobalEnergy

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeFreshRegister
open Matrix NativeSequentialUnitaryDensity
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators

noncomputable section
variable {d T A B P H : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [DecidableEq B]
  [Fintype P] [DecidableEq P] [DecidableEq H]

abbrev PublicEvent (P T H B : Type*) := (P × T) × H × B

def publicOf (pub : A → B) (e : LocalEvent P T H A) : PublicEvent P T H B :=
  (e.1,e.2.1,pub e.2.2)

def publicBranch (pub : A → B) (p : P) (t : T) (b : B)
    (U : Matrix (d × A) (d × A) ℂ) :
    Matrix (GlobalMem P d T A) (GlobalMem P d T A) ℂ :=
  sparseLift (localSelect p (fun i => decide (pub (i.2 t) = b))) (lift t U)

theorem publicBranch_eq_sum (pub : A → B) (p : P) (t : T) (b : B)
    (U : Matrix (d × A) (d × A) ℂ) :
    publicBranch pub p t b U =
      ∑ a ∈ Finset.univ.filter (fun a => pub a = b), localBranch p t a U := by
  classical
  ext i j
  simp only [publicBranch,localBranch,Matrix.sum_apply,localLift_apply,decide_eq_true_eq]
  by_cases hh : ∀ q, q ≠ p → i q = j q
  · have hh' (Q : Prop) : (Q ∧ ∀ q, q ≠ p → i q = j q) ↔ Q :=
      ⟨And.left, fun h => ⟨h,hh⟩⟩
    simp only [hh',Finset.sum_filter]
    by_cases hi : pub ((i p).2 t) = b
    · simp only [hi,ite_true]
      rw [Finset.sum_eq_single ((i p).2 t)]
      · simp [hi]
      · intro a _ ha
        by_cases hpa : pub a = b <;> simp [hpa,Ne.symm ha]
      · simp
    · simp only [hi,ite_false]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases he : (i p).2 t = a
      · subst a; simp [hi]
      · simp [he]
  · have hh' (Q : Prop) : ¬(Q ∧ ∀ q, q ≠ p → i q = j q) :=
      fun h => hh h.2
    simp only [hh',ite_false,Finset.sum_const_zero]

def publicPath (pub : A → B) (U : H → Matrix (d × A) (d × A) ℂ) :
    List (PublicEvent P T H B) → Matrix (GlobalMem P d T A) (GlobalMem P d T A) ℂ
  | [] => 1
  | ((p,t),h,b)::l => publicBranch pub p t b (U h) * publicPath pub U l

def refinements (pub : A → B) : List (PublicEvent P T H B) → Finset (List (LocalEvent P T H A))
  | [] => {[]}
  | (pt,h,b)::l => (Finset.univ.filter fun a => pub a = b).biUnion fun a =>
      (refinements pub l).image fun q => (pt,h,a)::q

theorem mem_refinements (pub : A → B) (l : List (PublicEvent P T H B))
    (m : List (LocalEvent P T H A)) :
    m ∈ refinements pub l ↔ m.map (publicOf pub) = l := by
  induction l generalizing m with
  | nil => simp [refinements]
  | cons e l ih =>
    rcases e with ⟨pt,h,b⟩
    cases m with
    | nil => simp [refinements]
    | cons x m =>
      rcases x with ⟨pt',h',a⟩
      simp only [refinements,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_image, List.cons.injEq, List.map_cons,publicOf,Prod.mk.injEq]
      constructor
      · rintro ⟨a',hb,q,hq,⟨h₁,h₂,he⟩,hm⟩
        subst a'; subst q
        exact ⟨⟨h₁.symm,h₂.symm,hb⟩,(ih m).mp hq⟩
      · rintro ⟨⟨h₁,h₂,hb⟩,hm⟩
        exact ⟨a,hb,m,(ih m).mpr hm,⟨h₁.symm,h₂.symm,rfl⟩,rfl⟩

theorem publicPath_eq_sum (pub : A → B) (U : H → Matrix (d × A) (d × A) ℂ)
    (l : List (PublicEvent P T H B)) :
    publicPath pub U l = ∑ q ∈ refinements pub l, localNewPath U q := by
  classical
  induction l with
  | nil => simp [publicPath,refinements,localNewPath]
  | cons e l ih =>
    rcases e with ⟨⟨p,t⟩,h,b⟩
    rw [publicPath,publicBranch_eq_sum,ih,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [refinements,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_image]
      · rfl
      · intro u _ v _ he
        exact (List.cons.inj he).2
    · intro a _ a' _ ha
      refine Finset.disjoint_left.mpr ?_
      intro q hq hq'
      obtain ⟨u,_,he⟩ := Finset.mem_image.mp hq
      obtain ⟨v,_,he'⟩ := Finset.mem_image.mp hq'
      exact ha (congrArg (fun i : LocalEvent P T H A => i.2.2) (List.cons.inj (he.trans he'.symm)).1)

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.publicPath_eq_sum
