import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodePresentation

/-! Interface between the additive code presentation and the root
rounding proof. The downstream argument uses these six properties,
not an equality between the Hilbert-space laws of two independently
charted finite fields. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace HaltingLCS.NativeStableRootCode

open Matrix Papers.LowTotalDegree.BCSHalting CVY CVY.Weighted
open CVYBase (Binary hsSq)
open HaltingLCSCodeNamedPresentation (realExpect generatorLabel)

noncomputable section

structure Model {n l : ℕ} (v : Fin l → Binary n) (μ : PMF (Fin l)) where
  Gen : Type
  finiteGen : Fintype Gen
  label : Gen → Binary n
  designated : Fin l → Gen
  designated_label : ∀ j, label (designated j) = v j
  relatorLaw : PMF (CVYFullWordWalk.Word Gen)
  finiteLaw : relatorLaw.support.Finite
  rationalLaw : HasRationalMass μ → HasRationalMass relatorLaw
  relator_length : ∀ w ∈ relatorLaw.support, w.length ≤ 4
  honest : ∀ {G : Type} [Group G] (ρ : Multiplicative (Binary n) →* G)
    (w : CVYFullWordWalk.Word Gen), w ∈ relatorLaw.support →
      CVYFullWordWalk.eval (fun s => ρ (Multiplicative.ofAdd (label s))) w = 1
  stable : ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (U : Gen → unitary (Matrix D D ℂ)),
    ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
      bitRealExpect μ (fun j => hsSq ((U (designated j)).val -
        (π (Multiplicative.ofAdd (v j))).val)) ≤
      HaltingLCSCodePresentation.absoluteConstant *
        realExpect relatorLaw (fun w => hsSq ((CVYFullWordWalk.eval U w).val - 1))

def standard {n l : ℕ} (v : Fin l → Binary n) (μ : PMF (Fin l)) : Model v μ where
  Gen := HaltingLCSCodePresentation.Gen v μ
  finiteGen := Fintype.ofFinite _
  label := generatorLabel (HaltingLCSCodePresentation.labels v μ)
  designated := HaltingLCSCodePresentation.designated v μ
  designated_label := HaltingLCSCodePresentation.designated_label v μ
  relatorLaw := HaltingLCSCodePresentation.relatorLaw v μ
  finiteLaw := HaltingLCSCodePresentation.relatorLaw_finite v μ
  rationalLaw := HaltingLCSCodePresentation.relatorLaw_rational v μ
  relator_length := HaltingLCSCodePresentation.relator_length v μ
  honest := HaltingLCSCodePresentation.honest_homomorphism v μ
  stable := HaltingLCSCodePresentation.stability v μ

theorem designated_injective {n l : ℕ} {v : Fin l → Binary n} {μ : PMF (Fin l)}
    (C : Model v μ) (hv : Function.Injective v) : Function.Injective C.designated := by
  intro i j hij
  apply hv
  simpa only [C.designated_label] using congrArg C.label hij

end
end HaltingLCS.NativeStableRootCode

#print axioms HaltingLCS.NativeStableRootCode.standard
#print axioms HaltingLCS.NativeStableRootCode.designated_injective
