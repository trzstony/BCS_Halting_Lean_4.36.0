import NativeKernelPaddedInterpolation
import NativeKernelGrid

/-! Exact polynomial-time prefix substitutions for the honest partial
sums. The bounded native range is filtered to exactly H^t; a prefix is
numbered by the same little-endian radix equivalence as the padded grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelHonestPrefix

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelCode HaltingLCSKernelSampler
open HaltingLCS.NativeFieldMasks
open NativeKernelPaddedInterpolation
open scoped BigOperators

section ExactPrefix

variable {A : Type} [AddCommMonoid A] {h m t : ℕ}

/-- Keep the supplied right point outside the already substituted prefix. -/
def prefixPoint (y : Fin m → A) (a : Fin t → A) (j : Fin m) : A :=
  if hj : j.val < t then a ⟨j.val,hj⟩ else y j

theorem prefixPoint_update (ht : t ≤ m) (y : Fin m → A) (a : Fin t → A)
    (j : Fin t) (b : A) :
    Function.update (prefixPoint y a) (Fin.castLE ht j) b =
      prefixPoint y (Function.update a j b) := by
  funext k
  by_cases hk : k.val < t
  · by_cases H : k.val = j.val
    · have h₁ : k = Fin.castLE ht j := Fin.ext H
      have h₂ : (⟨k.val,hk⟩ : Fin t) = j := Fin.ext H
      rw [h₁,Function.update_self]
      have hj : (Fin.castLE ht j).val < t := j.isLt
      rw [prefixPoint,dite_eq_left hj]
      have hc : (⟨(Fin.castLE ht j).val,hj⟩ : Fin t) = j := Fin.ext rfl
      rw [hc,Function.update_self]
    · have h₁ : k ≠ Fin.castLE ht j := fun q => H (congrArg Fin.val q)
      have h₂ : (⟨k.val,hk⟩ : Fin t) ≠ j := fun q => H (congrArg Fin.val q)
      rw [Function.update_of_ne h₁,prefixPoint,dite_eq_left hk,prefixPoint,dite_eq_left hk,
        Function.update_of_ne h₂]
  · have h₁ : k ≠ Fin.castLE ht j := fun q => hk ((congrArg Fin.val q).symm ▸ j.isLt)
    rw [Function.update_of_ne h₁,prefixPoint,dite_eq_right hk,prefixPoint,dite_eq_right hk]

private theorem sumCoords_map_prefix (ht : t ≤ m) (e : Fin h → A) (ks : List (Fin t))
    (f : (Fin m → A) → A) (y : Fin m → A) (a : Fin t → A) :
    sumCoords e (ks.map (Fin.castLE ht)) f (prefixPoint y a) =
      sumCoords e ks (fun b => f (prefixPoint y b)) a := by
  induction ks generalizing f with
  | nil => rfl
  | cons j ks ih =>
    simp only [List.map_cons,sumCoords]
    rw [ih]
    congr 1
    funext p
    simp_rw [prefixPoint_update ht y p j]

private theorem take_finRange_prefix (ht : t ≤ m) :
    (List.finRange m).take t = (List.finRange t).map (Fin.castLE ht) := by
  apply List.ext_getElem (by simp [Nat.min_eq_left ht])
  intro i hi₁ hi₂
  apply Fin.ext
  simp

/-- The pinned recursive partial-linear evaluation really is a sum
over H^t, with each prefix used exactly once and the suffix unchanged. -/
theorem sumCoords_prefix (ht : t ≤ m) (e : Fin h → A)
    (f : (Fin m → A) → A) (y : Fin m → A) :
    sumCoords e ((List.finRange m).take t) f y =
      ∑ a : Fin t → Fin h, f (prefixPoint y (e ∘ a)) := by
  let a₀ (j : Fin t) := y (Fin.castLE ht j)
  have hy : prefixPoint y a₀ = y := by
    funext j
    by_cases hj : j.val < t
    · rw [prefixPoint,dite_eq_left hj]
      rfl
    · rw [prefixPoint,dite_eq_right hj]
  calc
    _ = sumCoords e ((List.finRange m).take t) f (prefixPoint y a₀) := congrArg _ hy.symm
    _ = sumCoords e (List.finRange t) (fun b => f (prefixPoint y b)) a₀ := by
      rw [take_finRange_prefix ht,sumCoords_map_prefix ht]
    _ = _ := sumCoords_finRange e _ _

theorem sumCoords_prefix_radix (ht : t ≤ m) (e : Fin h → A)
    (f : (Fin m → A) → A) (y : Fin m → A) :
    sumCoords e ((List.finRange m).take t) f y =
      ∑ i : Fin (h ^ t), f (prefixPoint y (e ∘ finFunctionFinEquiv.symm i)) := by
  rw [sumCoords_prefix ht]
  exact (finFunctionFinEquiv.symm.sum_comp (fun a : Fin t → Fin h => f (prefixPoint y (e ∘ a)))).symm

end ExactPrefix

section NativePrefix

abbrev CounterInput := ℕ × ℕ
def encCounter : CounterInput ↪ List Bool := encPair encUnary encUnary

/-- On malformed inputs, do not materialize the unbounded power in
unary. On genuine inputs the filter retains exactly the desired list. -/
def prefixIndices (p : CounterInput) : List ℕ :=
  (List.range ((kernelN p.1)^2)).filter (fun j => decide (j < (kernelH p.1)^p.2))

theorem prefixIndices_polytime :
    ComputableInPolyTime prefixIndices encCounter (encList encUnary) := by
  let c := fst encUnary encUnary
  have hn := kernelN_polytime.comp c
  have hlen : ComputableInPolyTime (fun p : CounterInput => (kernelN p.1)^2) encCounter encUnary := by
    simpa only [encCounter,pow_two,Function.comp_def] using unary_mul' hn hn
  let u := fst encCounter encUnary
  let j := snd encCounter encUnary
  have hH := (unary_to_binary.comp kernelH_polytime).comp (c.comp u)
  have hp := binary_pow' hH (u.snd')
  exact filterWithInput (range.comp hlen) (binary_lt' (unary_to_binary.comp j) hp)

private theorem filter_range_prefix (bound cap : ℕ) :
    (List.range bound).filter (fun j => decide (j < cap)) = List.range (min bound cap) := by
  induction bound with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : n < cap
    · rw [Nat.min_eq_left h.le,Nat.min_eq_left (by omega : n + 1 ≤ cap),List.range_succ]
      simp [h]
    · rw [Nat.min_eq_right (by omega : cap ≤ n),Nat.min_eq_right (by omega : cap ≤ n + 1)]
      simp [h]

theorem prefixIndices_exact (n t : ℕ) (ht : t ≤ kernelM n) :
    prefixIndices (n,t) = List.range ((kernelH n)^t) := by
  unfold prefixIndices
  rw [filter_range_prefix,Nat.min_eq_right]
  have h : 0 < kernelH n := (by decide : 0 < 4).trans_le (kernelH_ge n)
  exact (Nat.pow_le_pow_right h ht).trans (kernelHeightPower_le n)

abbrev PrefixInput := Input × (ℕ × ℕ)
def encPrefix : PrefixInput ↪ List Bool := encPair encInput (encPair encUnary encUnary)

private theorem width_polytime : ComputableInPolyTime width encInput encUnary := by
  unfold encInput encFieldParams width; fun_prop
private theorem side_polytime : ComputableInPolyTime side encInput encUnary := by
  unfold encInput side; fun_prop
private theorem dimension_polytime : ComputableInPolyTime dimension encInput encUnary := by
  unfold encInput dimension; fun_prop
private theorem point_polytime : ComputableInPolyTime point encInput encWords := by
  unfold encInput point; fun_prop

def leftWords (p : Input) : Words :=
  (List.range (dimension p)).map fun j => (point p).getD j []

theorem leftWords_polytime : ComputableInPolyTime leftWords encInput encWords :=
  mapWithInput (f := fun p j => (point p).getD j []) (range.comp dimension_polytime)
    (listGetDWithInput (point_polytime.comp (fst encInput encUnary)) (snd encInput encUnary) [])

def prefixRightAt (q : PrefixInput × ℕ) : Word :=
  let p := q.1.1
  let j := q.2
  if j < q.1.2.1 then
    Cslib.BitString.lowBits (width p) (radixDigit (side p) q.1.2.2 j)
  else
    (point p).getD (dimension p + j) []

theorem prefixRightAt_polytime :
    ComputableInPolyTime prefixRightAt (encPair encPrefix encUnary) encBits := by
  let a := fst encPrefix encUnary
  let p := a.fst'
  let j := snd encPrefix encUnary
  have htest := unary_lt' j a.snd'.fst'
  have hpre := bitsLow (width_polytime.comp p)
    (digit_polytime.comp ((side_polytime.comp p).prod (a.snd'.snd'.prod j)))
  have hsuf := listGetDWithInput (point_polytime.comp p)
    (unary_add' (dimension_polytime.comp p) j) []
  change ComputableInPolyTime (fun q : PrefixInput × ℕ =>
    if q.2 < q.1.2.1 then
      Cslib.BitString.lowBits (width q.1.1) (radixDigit (side q.1.1) q.1.2.2 q.2)
    else (point q.1.1).getD (dimension q.1.1 + q.2) []) _ _
  simpa only [Function.comp_def,decide_eq_true_eq] using htest.ite hpre hsuf

def prefixRightWords (q : PrefixInput) : Words :=
  (List.range (dimension q.1)).map (fun j => prefixRightAt (q,j))

theorem prefixRightWords_polytime : ComputableInPolyTime prefixRightWords encPrefix encWords :=
  mapWithInput (f := fun q j => prefixRightAt (q,j))
    (range.comp (dimension_polytime.comp (fst encInput (encPair encUnary encUnary)))) prefixRightAt_polytime

def atPrefix (q : PrefixInput) : Input :=
  let ⟨p,_,_⟩ := q
  (p.1,size p,side p,dimension p,checks p,leftWords p ++ prefixRightWords q)

theorem atPrefix_polytime : ComputableInPolyTime atPrefix encPrefix encInput := by
  let f := fst encInput (encPair encUnary encUnary)
  let v := listAppend' (leftWords_polytime.comp f) prefixRightWords_polytime
  unfold encInput encFieldParams encPrefix at *
  exact f.fst'.prod (f.snd'.fst'.prod (f.snd'.snd'.fst'.prod
    (f.snd'.snd'.snd'.fst'.prod (f.snd'.snd'.snd'.snd'.fst'.prod v))))

end NativePrefix
end HaltingLCS.NativeKernelHonestPrefix

#print axioms HaltingLCS.NativeKernelHonestPrefix.sumCoords_prefix_radix
#print axioms HaltingLCS.NativeKernelHonestPrefix.prefixIndices_polytime
#print axioms HaltingLCS.NativeKernelHonestPrefix.prefixIndices_exact
#print axioms HaltingLCS.NativeKernelHonestPrefix.atPrefix_polytime
