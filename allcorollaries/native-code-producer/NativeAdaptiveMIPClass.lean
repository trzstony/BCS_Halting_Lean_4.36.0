import NativeMIPAdaptivePolynomial
import NativeAdaptivePhysicalRE

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

/-- Completeness with supremum at least 2/3, including a supremum
that need not be attained. Soundness is at most 1/2. Every finite strategy
has one positive finite local dimension and one private history strategy;
the earlier instrument simulation covers differing local dimensions. -/
def MIPStar (P : Input → Prop) : Prop :=
  ∃ V : Verifier, PolynomialVerifier V ∧ V.WellFormed ∧
    ∀ w, (P w → ∀ t : ℝ, t < 2/3 → physicalWinAbove V t w) ∧
      (¬ P w → ¬ physicalWinAbove V (1/2) w)

theorem physicalWinAbove_mono (V : Verifier) {s t : ℝ} (h : s ≤ t)
    (w : Input) : physicalWinAbove V t w → physicalWinAbove V s w := by
  rintro ⟨d,hd,U,hU,v,hv,hs⟩
  exact ⟨d,hd,U,hU,v,hv,h.trans_lt hs⟩

/-- Effective upper bound, without assuming attainment of the supremum. -/
theorem mipStar_subset_RE {P : Input → Prop} (h : MIPStar P) : REPred P := by
  obtain ⟨V,_,hw,hV⟩ := h
  apply (physicalWinAbove_re V hw 7 12 (by decide)).of_eq
  intro w
  constructor
  · intro ht
    by_contra hn
    exact (hV w).2 hn (physicalWinAbove_mono V (by norm_num) w ht)
  · intro hp
    exact (hV w).1 hp _ (by norm_num)

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.mipStar_subset_RE
