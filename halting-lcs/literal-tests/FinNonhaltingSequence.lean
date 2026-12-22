import ExactRootValues
import NonhaltingSequence
import ActualSequence
import Papers.LowTotalDegree.BCSHalting.TracialIndexReindex

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
open scoped Topology BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.LiteralTests
open Filter Matrix Turing HaltingLCS.NormalizedTiling
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows BaseRestrictionGap TracialIndexReindex

noncomputable section

theorem monoidHom_value {S G H : Type} [Group G] [Group H] (f : G →* H)
    (u : S → G) (w : Word S) : value (f ∘ u) w = f (value u w) := by
  induction w with
  | nil => exact f.map_one.symm
  | cons a w ih =>
    rcases a with ⟨s,b⟩
    cases b <;> simp only [value_cons, Bool.false_eq_true, ite_false, ite_true,
      Function.comp_apply, map_mul, map_inv, ih]

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {mark : Finset (Fin T.length)}
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem markerRoot_reindex (u : JN T r hr mark → U D) (e : D ≃ E) :
    hsDistance (markerRoot T r hr mark (unitaryReindex e ∘ u)) 1 =
      hsDistance (markerRoot T r hr mark u) 1 := by
  unfold markerRoot
  rw [monoidHom_value]
  exact (congrArg (hsDistance (unitaryReindex e (value u (actualJointMarker T r hr mark))))
    (map_one (unitaryReindex e)).symm).trans
      (hsDistance_reindex e (value u (actualJointMarker T r hr mark)) 1)

theorem jointMean_reindex (u : JN T r hr mark → U D) (e : D ≃ E) :
    jointMean T r hr mark (unitaryReindex e ∘ u) = jointMean T r hr mark u := by
  unfold jointMean
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  unfold wordDefect
  change CVYBase.hsSq ((value (unitaryReindex e ∘ u) w.val).val - (1 : U E).val) =
    CVYBase.hsSq ((value u w.val).val - (1 : U D).val)
  rw [← distance_sq_eq, ← distance_sq_eq, monoidHom_value]
  have h := hsDistance_reindex e (value u w.val) 1
  rw [map_one] at h
  rw [h]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable (r : ℕ) (hr : 4 < r)

abbrev witnessTiles (w : NonhaltingWitness r hr Γ Λ) := compiledTiles w.1.val.1 w.1.val.2
abbrev witnessMark (w : NonhaltingWitness r hr Γ Λ) := compiledMarks w.1.val.1 w.1.val.2
abbrev witnessDim (w : NonhaltingWitness r hr Γ Λ) := Fintype.card ↥w.2.2.1

theorem witnessDim_pos (w : NonhaltingWitness r hr Γ Λ) : 0 < witnessDim r hr w := by
  obtain ⟨x,hx⟩ := w.2.2.2.property.1
  let : Nonempty ↥w.2.2.1 := ⟨⟨x,hx⟩⟩
  exact Fintype.card_pos

def finWitnessTuple (w : NonhaltingWitness r hr Γ Λ) :
    JN (witnessTiles r hr w) r hr (witnessMark r hr w) → U (Fin (witnessDim r hr w)) :=
  unitaryReindex (Fintype.equivFin ↥w.2.2.1) ∘ w.2.2.2.val

theorem finWitness_marker (w : NonhaltingWitness r hr Γ Λ) :
    1 / 2 ≤ hsDistance (markerRoot (witnessTiles r hr w) r hr (witnessMark r hr w)
      (finWitnessTuple r hr w)) 1 := by
  unfold finWitnessTuple
  rw [markerRoot_reindex]
  exact w.2.2.2.property.2

theorem finWitness_mean (w : NonhaltingWitness r hr Γ Λ) :
    jointMean (witnessTiles r hr w) r hr (witnessMark r hr w) (finWitnessTuple r hr w) =
      witnessDefect r hr w := by
  unfold finWitnessTuple
  exact jointMean_reindex _ _


theorem rounded_finWitness_sequence {ω : Filter ℕ}
    (w : ℕ → NonhaltingWitness r hr Γ Λ)
    (h : Tendsto (witnessDefect r hr ∘ w) ω (𝓝 0)) :
    ∃ π : ∀ n, PairRepr (D := Fin (witnessDim r hr (w n))) (witnessTiles r hr (w n)) r hr,
      Tendsto (fun n => ∑ s : ActualSeed (witnessTiles r hr (w n)) r hr,
        (seedWeight r hr _ _ _ s : ℝ) *
          hsDistance (value (replacePublic (witnessTiles r hr (w n)) r hr (witnessMark r hr (w n))
            (finWitnessTuple r hr (w n)) (π n))
            (actualLiteral (witnessTiles r hr (w n)) r hr (witnessMark r hr (w n)) s)) 1 ^ 2) ω (𝓝 0) ∧
      ∀ᶠ n in ω, 1 / 4 ≤ hsDistance
        (replacedMarker (witnessTiles r hr (w n)) r hr (witnessMark r hr (w n)) (π n)) 1 := by
  apply round_varying_sequence ω (fun n => witnessTiles r hr (w n)) r hr
    (fun n => witnessMark r hr (w n)) (fun n => witnessDim r hr (w n))
    (fun n => witnessDim_pos r hr (w n)) (fun n => finWitnessTuple r hr (w n))
  · exact h.congr (fun n => (finWitness_mean r hr (w n)).symm)
  · exact Eventually.of_forall (fun n => finWitness_marker r hr (w n))

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.finWitness_marker
#print axioms HaltingLCS.LiteralTests.finWitness_mean
#print axioms HaltingLCS.LiteralTests.rounded_finWitness_sequence
