import NativeAdaptiveMIPClass
import NativeAdaptiveInstrumentEquivalence

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript
open NativeFreshRegister

/-- Ordinary finite-dimensional MIP* with polynomial-time classical
adaptive verifier, arbitrary mixed state and local instruments, arbitrary
finite local dimensions, private records, and the standard fixed gap.
Completeness refers to the supremum, not its attainment. -/
def OrdinaryMIPStar (P : Input → Prop) : Prop :=
  ∃ V : Verifier, PolynomialVerifier V ∧ ∃ hw : V.WellFormed,
    ∀ w, (P w → ∀ t : ℝ, t < 2/3 → InstrumentWinAbove V hw t w) ∧
      (¬ P w → ¬ InstrumentWinAbove V hw (1/2) w)

theorem ordinaryMIPStar_iff_physical {P : Input → Prop} :
    OrdinaryMIPStar P ↔ MIPStar P := by
  constructor
  · rintro ⟨V,hpoly,hw,h⟩
    refine ⟨V,hpoly,hw,fun w => ⟨?_,?_⟩⟩
    · intro hp t ht
      exact (instrumentWinAbove_iff_physical V hw t w).mp ((h w).1 hp t ht)
    · intro hn ht
      exact (h w).2 hn ((instrumentWinAbove_iff_physical V hw _ w).mpr ht)
  · rintro ⟨V,hpoly,hw,h⟩
    refine ⟨V,hpoly,hw,fun w => ⟨?_,?_⟩⟩
    · intro hp t ht
      exact (instrumentWinAbove_iff_physical V hw t w).mpr ((h w).1 hp t ht)
    · intro hn ht
      exact (h w).2 hn ((instrumentWinAbove_iff_physical V hw _ w).mp ht)

theorem ordinaryMIPStar_subset_RE {P : Input → Prop} (h : OrdinaryMIPStar P) : REPred P :=
  mipStar_subset_RE (ordinaryMIPStar_iff_physical.mp h)

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.ordinaryMIPStar_subset_RE
