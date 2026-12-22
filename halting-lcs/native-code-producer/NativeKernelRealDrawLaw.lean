import NativeKernelDraws
import Mathlib.Basic.Real.Basic

/-! The exact weighted mean of the emitted draw list, before interpreting
native radix labels in the chosen field. Both the outer and second
layers use this identity; the input law need not be uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeKernelRealDrawLaw

open HaltingLCS.NativeKernelDraws
open HaltingLCS.NativeRootMassArithmetic (Fraction)

noncomputable section

def value (w : Fraction) : ℝ := (w.1 : ℝ) / w.2

theorem occurrence_mass (branch directions : ℕ) (x : Item) :
    value (makeOccurrence branch directions x).2 = value x.1.2 / 3 / directions := by
  simp only [makeOccurrence,value,Nat.cast_mul,Nat.cast_ofNat,div_div,mul_assoc]

def expect (S : List Occurrence) (f : Draw → ℝ) : ℝ :=
  (S.map (fun x => value x.2 * f x.1)).sum

theorem append (S T : List Occurrence) (f : Draw → ℝ) :
    expect (S ++ T) f = expect S f + expect T f := by
  simp [expect,List.sum_append]

theorem flatMap {A : Type} (T : List A) (rows : A → List Occurrence) (f : Draw → ℝ) :
    expect (T.flatMap rows) f = (T.map fun a => expect (rows a) f).sum := by
  induction T with
  | nil => rfl
  | cons a as ih =>
    simpa only [List.flatMap_cons, List.map_cons, List.sum_cons, append] using
      congrArg (expect (rows a) f + ·) ih

theorem lines (ls : List NativeCVYLines.PairCode) (f : Draw → ℝ) :
    expect (sampleLines ls) f =
      (ls.map fun p => f (0,p.1,p.2)).sum / ls.length / 3 := by
  unfold expect sampleLines value
  simp only [List.map_map, Function.comp_def, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one, div_div]
  rw [List.sum_map_mul_left]
  simp only [div_eq_mul_inv]
  ring

theorem directions (branch : ℕ) (ls : List ℕ) (j : ℕ) (w : Fraction) (f : Draw → ℝ) :
    expect (sampleDirections branch (ls,j,w)) f =
      value w * (ls.map fun v => f (branch,j,v)).sum / ls.length / 3 := by
  unfold sampleDirections expect
  rw [List.map_map]
  have hf (v : ℕ) : value (makeOccurrence branch ls.length ((j,w),v)).2 *
      f (makeOccurrence branch ls.length ((j,w),v)).1 =
      (value w / 3 / ls.length) * f (branch,j,v) := by
    rw [occurrence_mass]
    rfl
  simp only [Function.comp_def,hf]
  rw [List.sum_map_mul_left]
  ring

theorem branch (tag : ℕ) (dirs : List ℕ) (rows : List (ℕ × Fraction)) (f : Draw → ℝ) :
    expect (sampleBranch tag (dirs,rows)) f =
      (rows.map fun j => value j.2 * (dirs.map fun v => f (tag,j.1,v)).sum / dirs.length / 3).sum := by
  unfold sampleBranch
  rw [flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact directions tag dirs j.1 j.2 f

theorem full (x : Input) (f : Draw → ℝ) :
    let ls := NativeCVYLines.ordinaryLines (NativeKernelResources.profile (x.1,true))
    let ds := pointLabels (x.1,true)
    let js := pointLabels (x.1,false)
    expect (draws x) f =
      (ls.map (fun a => f (0,a.1,a.2))).sum / ls.length / 3 +
        ((partialNames js).map fun j => value j.2 * (ds.map fun v => f (1,j.1,v)).sum / ds.length / 3).sum +
        ((weightedNames x.2).map fun j => value j.2 * (ds.map fun v => f (2,j.1,v)).sum / ds.length / 3).sum := by
  simp only [draws,linesOf,partialOf,linkOf,append,lines,branch]

end
end HaltingLCS.NativeKernelRealDrawLaw

#print axioms HaltingLCS.NativeKernelRealDrawLaw.full
