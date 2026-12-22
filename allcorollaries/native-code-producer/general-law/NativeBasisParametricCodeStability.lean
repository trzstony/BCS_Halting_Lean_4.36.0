import NativeBasisParametricJointLaw
import NativeBasisParametricAnalytic
import JointDefect

set_option autoImplicit false
set_option maxHeartbeats 760000
open scoped BigOperators Matrix.Norms.Frobenius

/-! Per-root additive-code stability and the exact change of additive
coordinate system into the basis-parametric analytic root layer. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open HaltingLCSCodeNamedPresentation (realExpect)
open CVYBase (Binary hsSq hsSq_nonneg)
open CVY.Weighted
open HaltingLCS.LiteralTests (Root massRat_toReal supportedWeight_real_transport
  additive_pair_le_joined joined_mean_eq seedWeight)
open HaltingLCS.NativeBasisParametricFive

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)
variable (hR : ∀ q, HasRationalMass (R.law q))
variable (literal : Trial B r hr → Word (PublicName R))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

def wordDefect (U : JointName R → unitary (Matrix D D ℂ)) (w : Word (JointName R)) : ℝ :=
  hsSq ((value U w).val - 1)

local instance : Fintype (Set.range (jointWord R B literal)) := Fintype.ofFinite _

def jointMean (U : JointName R → unitary (Matrix D D ℂ)) : ℝ :=
  ∑ x : Set.range (jointWord R B literal),
    (supportMass R B hR literal x : ℝ) * wordDefect R U x.val

omit [Nonempty D] in
theorem jointMean_eq (U : JointName R → unitary (Matrix D D ℂ)) :
    jointMean R B hR literal U =
      ∑ a : JointTicket R B, (jointWeight R B hR a : ℝ) * wordDefect R U (jointWord R B literal a) :=
  supportedWeight_real_transport _ _ _

theorem per_pair_code_defect_le (c : Word (JointName R) → ℝ) (hc : ∀ w, 0 ≤ c w) (q : Root r hr) :
    (∑ a : CodeWord R q, (additiveWeight R hR q a : ℝ) * c (jointWord R B literal (.inr ⟨q,a⟩))) ≤
      (2 * Fintype.card (Root r hr) : ℝ) *
        ∑ x : Set.range (jointWord R B literal), (supportMass R B hR literal x : ℝ) * c x.val := by
  unfold supportMass
  rw [show _ = ∑ a : JointTicket R B, (jointWeight R B hR a : ℝ) * c (jointWord R B literal a)
    from supportedWeight_real_transport _ _ _]
  exact additive_pair_le_joined
    (L := Trial B r hr) (P := Root r hr) (C := fun p => ↥(CodeWord R p))
    (weight B r hr) (additiveWeight R hR)
    (fun a => (weight_pos B r hr a).le) (fun p w => (additiveWeight_pos R hR p w).le)
    (fun a => c (jointWord R B literal a)) (fun _ => hc _) q

omit [Nonempty D] in
theorem actual_code_mean_eq (U : JointName R → unitary (Matrix D D ℂ)) (q : Root r hr) :
    realExpect (additiveLaw R q)
      (fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName R q) w).val - 1)) =
    ∑ a : CodeWord R q,
      (additiveWeight R hR q a : ℝ) *
        wordDefect R U (jointWord R B literal (.inr ⟨q,a⟩)) := by
  classical
  let P := additiveLaw R q
  let C := CodeGen R q
  let c : CVYFullWordWalk.Word C → ℝ :=
    fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName R q) w).val - 1)
  let f := fun w => (P w).toReal * c w
  have hf : Function.support f ⊆ P.support := by
    intro w h
    by_contra hn
    have hz : P w = 0 := by simpa [PMF.mem_support_iff] using hn
    apply h
    simp [f, hz]
  change ∑' w, f w = _
  rw [← tsum_subtype_eq_of_support_subset hf]
  let : Fintype P.support := (R.presentation q).finiteLaw.fintype
  rw [tsum_fintype (L := SummationFilter.unconditional _) (fun w : P.support => f w.val)]
  apply Finset.sum_congr rfl
  intro a _
  have hm : (P a.val).toReal = (additiveWeight R hR q a : ℝ) :=
    massRat_toReal _ _ _
  dsimp only [f]
  rw [hm]
  congr 1
  change c a.val = hsSq ((value U (rename (codeName R q) a.val)).val - 1)
  rw [value_rename_joint, value_eq_cvy_eval]

theorem actual_pair_stability (U : JointName R → unitary (Matrix D D ℂ)) (q : Root r hr) :
    ∃ π : Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ),
      bitRealExpect (R.law q)
        (fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
          (π (Multiplicative.ofAdd (codeVector R q j))).val)) ≤
        (HaltingLCSCodePresentation.absoluteConstant * (2 * Fintype.card (Root r hr))) *
          jointMean R B hR literal U := by
  let S := R
  obtain ⟨π, hπ⟩ := (S.presentation q).stable
    (U ∘ codeName S q)
  refine ⟨π, ?_⟩
  have hb := per_pair_code_defect_le R B hR literal (wordDefect R U)
    (fun _ => hsSq_nonneg _) q
  rw [← actual_code_mean_eq R B hR literal U q] at hb
  have hc := mul_le_mul_of_nonneg_left hb HaltingLCSCodePresentation.absoluteConstant_nonneg
  rw [← mul_assoc] at hc
  have hcd (j : Fin (S.width q)) :
      codeName S q ((S.presentation q).designated j) =
        .inl (.inr ⟨q,j⟩) := codeName_designated S q j
  simp only [Function.comp_apply, hcd] at hπ
  exact hπ.trans hc


/-- Exact reparameterization of the rounded representation only. It does
not compare, replace or identify either detector's sample law. -/
def analysisRepr
    (ρ : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ)) :
    HaltingLCS.LiteralTests.PairRepr (D := D) T r hr :=
  fun q => (ρ q).comp
    (((HaltingLCS.LiteralTests.coefficientCoordinates T).symm.trans R.coords).toAddEquiv.toMultiplicative).toMonoidHom

omit [Nonempty D] in
theorem analysisRepr_value
    (ρ : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (q : Root r hr) (x : HaltingLCS.LiteralTests.V2 T) :
    HaltingLCS.LiteralTests.rootValue T r hr (analysisRepr R ρ) q x =
      ρ q (Multiplicative.ofAdd (R.coords x)) := by
  change ρ q (Multiplicative.ofAdd (R.coords ((HaltingLCS.LiteralTests.coefficientCoordinates T).symm
    (HaltingLCS.LiteralTests.coefficientCoordinates T x)))) = _
  rw [LinearEquiv.symm_apply_apply]

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.actual_pair_stability
#print axioms HaltingLCS.NativeBasisParametricJoint.analysisRepr_value
