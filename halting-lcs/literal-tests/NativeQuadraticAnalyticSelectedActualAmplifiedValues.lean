import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualFirstIdentities
import AuxiliaryOriginalAmplification

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.AuxiliaryGap HaltingLCSRootWords HaltingLCS.DetectingSupport
open SlofstraSixRows BaseRestrictionGap

noncomputable section
theorem monoidHom_value {S G H : Type} [Group G] [Group H] (f : G →* H)
    (u : S → G) (w : Word S) : value (f ∘ u) w = f (value u w) := by
  induction w with
  | nil => exact f.map_one.symm
  | cons a w ih =>
    rcases a with ⟨s,b⟩
    cases b <;> simp only [value_cons, Bool.false_eq_true, ite_false, ite_true,
      Function.comp_apply, map_mul, map_inv, ih]

variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim need : ℕ → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr)

def ampAt (i : ℕ) : U (Fin (dim i)) →* U (Fin (dimensions dim need i)) :=
  (reindexUnit dim need i).comp (originalAmplification dim need i)

theorem ampAt_distance (i : ℕ) (A B : U (Fin (dim i))) :
    hsDistance (ampAt dim need i A) (ampAt dim need i B) = hsDistance A B :=
  coordinate_amplification_distance dim need i A B

def amplifiedU (i : ℕ) : JN (T i) r hr (mark i) → U (Fin (dimensions dim need i)) :=
  ampAt dim need i ∘ U₀ i

def amplifiedPi (i : ℕ) : PairRepr (D := Fin (dimensions dim need i)) (T i) r hr :=
  fun q => (ampAt dim need i).comp (π i q)

theorem amplified_decoded_names (i : ℕ) :
    decodedName (T i) r hr (mark i) (amplifiedU T r hr mark dim need U₀ i)
      (amplifiedPi T r hr dim need π i) =
      ampAt dim need i ∘ decodedName (T i) r hr (mark i) (U₀ i) (π i) := by
  classical
  funext name
  cases name with
  | binary g => rfl
  | root j k hjk a =>
    by_cases ha : a ∈ V2 (T i)
    · simp only [decodedName, NativeQuadraticAnalytic.decodedName, dite_eq_left ha, rootValue, NativeQuadraticAnalytic.rootValue, amplifiedPi, MonoidHom.comp_apply,
        Function.comp_apply]
    · simp only [decodedName, NativeQuadraticAnalytic.decodedName, dite_eq_right ha, Function.comp_apply, map_one]

theorem amplified_rootMean (i : ℕ) :
    rootMean (T i) r hr (mark i) (amplifiedU T r hr mark dim need U₀ i)
      (amplifiedPi T r hr dim need π i) = rootMean (T i) r hr (mark i) (U₀ i) (π i) := by
  unfold rootMean rootDefect
  apply Finset.sum_congr rfl
  intro s _
  rw [amplified_decoded_names, monoidHom_value]
  have he := ampAt_distance dim need i (value (decodedName (T i) r hr (mark i) (U₀ i) (π i))
    (wordFor (T i) r hr s)) 1
  rw [map_one] at he
  rw [he]

theorem amplified_marker (i : ℕ) :
    hsDistance (value (decodedName (T i) r hr (mark i) (amplifiedU T r hr mark dim need U₀ i)
      (amplifiedPi T r hr dim need π i)) (markerWord (T i) r hr (mark i))) 1 =
    hsDistance (replacedMarker (T i) r hr (mark i) (π i)) 1 := by
  rw [amplified_decoded_names, monoidHom_value]
  let v := value (decodedName (T i) r hr (mark i) (U₀ i) (π i)) (markerWord (T i) r hr (mark i))
  change hsDistance (ampAt dim need i v) 1 = _
  have hv : v = replacedMarker (T i) r hr (mark i) (π i) :=
    decoded_marker_value (T i) r hr (mark i) (U₀ i) (π i)
  calc
    hsDistance (ampAt dim need i v) 1 = hsDistance v 1 := by
      simpa only [map_one] using ampAt_distance dim need i v 1
    _ = _ := congrArg (fun z : U (Fin (dim i)) => hsDistance z 1) hv


end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.amplified_rootMean
#print axioms HaltingLCS.QuadraticSelected.amplified_marker
