import NativeRevisionGroupCompactSemantics
import Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Matrix.Norms.Frobenius
namespace HaltingLCS.NativeRevisionGroupCompactWire
open NativeRevisionGroupSplit
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows BaseRestrictionGap

noncomputable section
variable {A I : Type} [DecidableEq A] (x : EncodedInput A)
variable (inc : I ↪ A) (hInc : ∀ a, inc a ∈ inventory x)

def denseName : I ↪ ℕ :=
  ⟨fun a => ordinal x (inc a), fun a b h =>
    inc.injective (ordinal_inj x (hInc a) (hInc b) h)⟩

theorem ev_eq_value {J G : Type} [Group G] (u : J → G) (w : Word J) :
    ev u w = value u w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨a,b⟩
    simp only [ev,NativeRevisionGroupSplit.letter,value_cons,ih]

def extendAssign {J K G : Type} [One G] (e : J ↪ K) (f : J → G) : K → G := by
  classical
  exact fun y => if h : ∃ a, e a = y then f h.choose else 1

theorem extendAssign_comp {J K G : Type} [One G] (e : J ↪ K) (f : J → G) :
    extendAssign e f ∘ e = f := by
  classical
  funext a
  have h : ∃ b, e b = e a := ⟨a,rfl⟩
  unfold Function.comp extendAssign
  rw [dite_eq_left h]
  exact congrArg f (e.injective h.choose_spec)

variable (rels : Fin x.1.length → Word I) (marker : Word I)
variable (hRel : ∀ i, (rels i).map (fun l => (inc l.1,l.2)) = (x.1.get i).1)
variable (hMarker : marker.map (fun l => (inc l.1,l.2)) = x.2)

include hRel in
theorem compact_rel_exact (i : Fin x.1.length) :
    word (inventory x,(x.1.get i).1) =
      (rels i).map (fun l => (denseName x inc hInc l.1,l.2)) := by
  rw [← hRel i]
  simp [word,letter,List.map_map,denseName,ordinal,Function.comp_def]

include hMarker in
theorem compact_marker_exact :
    (compact x).2.2 = marker.map (fun l => (denseName x inc hInc l.1,l.2)) := by
  change word (inventory x,x.2) = _
  rw [← hMarker]
  simp [word,letter,List.map_map,denseName,ordinal,Function.comp_def]

include hInc hRel hMarker in
theorem dense_positive
    (h : ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : I → G),
      (∀ i, value f (rels i) = 1) ∧ value f marker ≠ 1) :
    finiteQuotient (compact x).2.1 (compact x).2.2 := by
  classical
  obtain ⟨G,hG,hF,f,hR,hM⟩ := h
  let : Group G := hG
  let : Finite G := hF
  let u := extendAssign (denseName x inc hInc) f
  apply assignment_quotient _ _ u
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    subst r
    rw [compact_rel_exact x inc hInc rels hRel,ev_rename]
    change ev ((extendAssign (denseName x inc hInc) f) ∘ denseName x inc hInc) _ = 1
    rw [extendAssign_comp,ev_eq_value]
    exact hR i
  · rw [compact_marker_exact x inc hInc marker hMarker,ev_rename]
    change ev ((extendAssign (denseName x inc hInc) f) ∘ denseName x inc hInc) _ ≠ 1
    rw [extendAssign_comp,ev_eq_value]
    exact hM

include hInc hRel hMarker in
theorem dense_negative (ν : Fin x.1.length → ℚ) (δ : ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hmass : ∑ i, ν i = 1)
    (h : ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
      (v : I → U D), 1/2 ≤ hsDistance (value v marker) 1 →
        δ ≤ ∑ i, (ν i : ℝ) * hsDistance (value v (rels i)) 1 ^ 2)
    (α : ℚ) (_hα : 0 < α) (hαδ : (α : ℝ)^2 < δ) :
    RawObstruction (compact x) α := by
  classical
  intro D _ _ _ u hu
  by_contra! hm
  let v := u ∘ denseName x inc hInc
  have hMark : 1/2 ≤ hsDistance (value v marker) 1 := by
    rw [← ev_eq_value]
    change 1/2 ≤ hsDistance (ev (u ∘ denseName x inc hInc) marker) 1
    rw [← ev_rename,← compact_marker_exact x inc hInc marker hMarker]
    exact hm
  have hR (i : Fin x.1.length) : hsDistance (value v (rels i)) 1 ≤ (α : ℝ) := by
    rw [← ev_eq_value]
    change hsDistance (ev (u ∘ denseName x inc hInc) (rels i)) 1 ≤ _
    rw [← ev_rename,← compact_rel_exact x inc hInc rels hRel]
    exact hu _ (compact_rel x i)
  have hGap := h v hMark
  have hBound : (∑ i, (ν i : ℝ) * hsDistance (value v (rels i)) 1 ^ 2) ≤
      (α : ℝ)^2 := calc
    _ ≤ ∑ i, (ν i : ℝ) * (α : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hν i)
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hR i) _
    _ = _ := by rw [← Finset.sum_mul, ← Rat.cast_sum,hmass,Rat.cast_one,one_mul]
  exact (not_lt_of_ge (hGap.trans hBound)) hαδ

#print axioms dense_positive
#print axioms dense_negative
end
end HaltingLCS.NativeRevisionGroupCompactWire
