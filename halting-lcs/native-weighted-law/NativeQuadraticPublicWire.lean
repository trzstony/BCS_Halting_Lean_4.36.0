import NativeQuadraticRegistryModel
import Papers.LowTotalDegree.BCSHalting.CVYFullRelatorAveraging

/-! The same numeric public names occur in the five raw families,
the root registries, and the marked row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
namespace HaltingLCS.NativeQuadraticRowRegistry

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open CVYFullRelatorAveraging (occurrences)
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeBasisParametricFive (WireName tableWire tableWire_injective)
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeLiteralFiveEmission (root)
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeRootRegistry (pairCode pairCode_injective countAt countAt_eq_signed occurrencesOf_exact)
open HaltingLCS.NativeQuadraticBasisBridge
open HaltingLCS.NativeCoefficientRows (Row)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (D : PairRegistry (A T) r hr)

def publicWire : PublicName D → WireName
  | .inl g => .inr (tableWire r g)
  | .inr ⟨q,j⟩ => .inl ((pairCode q).1,(pairCode q).2,coeffWire T (D.label q j))

theorem publicWire_exact (a : PublicName D) :
    publicWire D a = rawWire T r hr (publicInterpret D a) := by
  rcases a with g | ⟨q,j⟩
  · rfl
  · simp only [publicWire,rawWire,publicInterpret,dite_eq_left (D.label q j).property,pairCode]

theorem publicWire_injective : Function.Injective (publicWire D) := by
  intro a b h
  rcases a with g | ⟨q,j⟩ <;> rcases b with f | ⟨p,i⟩
  · exact congrArg Sum.inl (tableWire_injective r (Sum.inr.inj h))
  · cases h
  · cases h
  · have h₀ := Sum.inl.inj h
    have he : q = p := pairCode_injective (Prod.ext (congrArg (fun t : ℕ × ℕ × Row => t.1) h₀)
      (congrArg (fun t : ℕ × ℕ × Row => t.2.1) h₀))
    subst p
    have hj : j = i := (D.label q).injective (coeffWire_injective T
      (congrArg (fun t : ℕ × ℕ × Row => t.2.2) h₀))
    cases hj
    rfl

private theorem count_name {A : Type} [DecidableEq A] (a : A) (w : List (A × Bool)) :
    (w.map Prod.fst).count a = w.count (a,false) + w.count (a,true) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨b,t⟩ := x
    by_cases h : b = a
    · subst b
      cases t <;> simp [List.count_cons, Bool.beq_eq_decide_eq, ih] <;> omega
    · have hn : ¬ a = b := Ne.symm h
      simp [List.count_cons, Bool.beq_eq_decide_eq, h,hn,ih]

local instance : DecidableEq (PublicName D) := Classical.decEq _

theorem publicWire_occurrences (q : Root r hr) (j : Fin (D.width q))
    (w : List (PublicName D × Bool)) :
    countAt (pairCode q) (coeffWire T (D.label q j)) (w.map (Prod.map (publicWire D) id)) =
      occurrences (.inr ⟨q,j⟩) w := by
  rw [countAt_eq_signed,occurrencesOf_exact]
  unfold occurrences
  let f := Prod.map (publicWire D) (id : Bool → Bool)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (publicWire_injective D (congrArg (fun t : WireName × Bool => t.1) h))
      (congrArg (fun t : WireName × Bool => t.2) h)
  have h0 : (w.map f).count (root (pairCode q) (coeffWire T (D.label q j)) false) =
      w.count (.inr ⟨q,j⟩,false) := List.count_map_of_injective w f hf (.inr ⟨q,j⟩,false)
  have h1 : (w.map f).count (root (pairCode q) (coeffWire T (D.label q j)) true) =
      w.count (.inr ⟨q,j⟩,true) := List.count_map_of_injective w f hf (.inr ⟨q,j⟩,true)
  rw [h0,h1,count_name]
  simp only [List.count_eq_countP, Bool.beq_eq_decide_eq]

end
end HaltingLCS.NativeQuadraticRowRegistry

#print axioms HaltingLCS.NativeQuadraticRowRegistry.publicWire_occurrences
