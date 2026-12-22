import NativeKernelNestedViews
import NativeKernelRealDrawLaw

/-! The native flattened table implements sampling an outer view then
that view's own inner test. The multiplication is on occurrence masses,
not on equivalence classes of equal payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeNestedOccurrenceLaw

open HaltingLCS.NativeKernelNestedViews HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeKernelRealDrawLaw (value)

noncomputable section

def mass (v : CoefficientView) : ℝ := value v.2.2.2.2

def expect (ls : List CoefficientView) (f : CoefficientView → ℝ) : ℝ :=
  (ls.map fun v => mass v * f v).sum

theorem flatten_mass (x : Before) :
    mass (flattenView x) = mass x.2.1 * mass x.2.2 := by
  simp only [mass,value,flattenView,mkWeight,Nat.cast_mul,mul_div_mul_comm]

theorem group_exact (x : Group) (f : CoefficientView → ℝ) :
    expect (group x) f =
      mass x.2.1 * expect (NativeKernelViews.table (inputFor x.2.1))
        (fun v => f (flattenView ((x.1,(x.2.2,0)),(x.2.1,v)))) := by
  unfold expect group
  simp only [List.map_map,Function.comp_def,flatten_mass,mul_assoc,List.sum_map_mul_left]

theorem expect_flatMap {A : Type} (xs : List A) (g : A → List CoefficientView)
    (f : CoefficientView → ℝ) :
    expect (xs.flatMap g) f = (xs.map fun a => expect (g a) f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold expect at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem flattened_exact (x : Outer) (f : CoefficientView → ℝ) :
    expect (flattened x) f =
      (x.2.zipIdx.map fun v => mass v.1 *
        expect (NativeKernelViews.table (inputFor v.1))
          (fun inner => f (flattenView (((widths x.2,globalCount x.1),(v.2,0)),(v.1,inner))))).sum := by
  unfold flattened
  rw [expect_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact group_exact ((widths x.2,globalCount x.1),v) f

theorem short_occurrence_exact (x : Outer) (f : CoefficientView → ℝ) :
    expect (shortTable x) f =
      ((flattened x).zipIdx.map fun v => mass v.1 * f (renumber v)).sum := by
  unfold expect shortTable
  simp only [List.map_map,Function.comp_def,mass,renumber]

attribute [local irreducible] NativeKernelViews.table inputFor flattenView widths globalCount in
theorem flattened_length (x : Outer) :
    (flattened x).length =
      (x.2.map (fun v => (NativeKernelViews.table (inputFor v)).length)).sum := by
  unfold flattened
  rw [List.length_flatMap]
  simp only [group,List.length_map]
  let f : CoefficientView → ℕ := fun v => (NativeKernelViews.table (inputFor v)).length
  have h := congrArg (List.map f) (List.zipIdx_map_fst 0 x.2)
  rw [List.map_map] at h
  exact congrArg List.sum h

end
end HaltingLCS.NativeNestedOccurrenceLaw

#print axioms HaltingLCS.NativeNestedOccurrenceLaw.flattened_exact
#print axioms HaltingLCS.NativeNestedOccurrenceLaw.short_occurrence_exact
#print axioms HaltingLCS.NativeNestedOccurrenceLaw.flatten_mass
#print axioms HaltingLCS.NativeNestedOccurrenceLaw.flattened_length
