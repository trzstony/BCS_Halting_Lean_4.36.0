import NativeGeneralComparisonCatalogueAndMasks
import NativeKernelPacketTable

/-! Only the CVY branch is rekeyed and half-weighted by the executable
join. The short branch already has its half-weighted slot law. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted
open HaltingLCSCodeView (Views CombinedTest combinedLaw)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeCVYDrawTransport (Reparam)
open NativeKernelPacketTable (halfCVY)
open NativeCodeFourierTickets (Packet)
open NativeConcreteKernel (K)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open scoped BigOperators

noncomputable section

def coreExpectation (l : List Packet) (f : PacketCore → ℝ) : ℝ :=
  expectation (l.map (fun p => (getCore p,p.2.2.2))) f

def doubleAlice (c : PacketCore) : PacketCore := ((2*c.1.1,c.1.2),c.2)

theorem getCore_half (p : Packet) : getCore (halfCVY p) = doubleAlice (getCore p) := rfl

theorem mass_half (p : Packet) : mass (halfCVY p).2.2.2 = mass p.2.2.2 / 2 := by
  simp only [halfCVY,mass,Nat.cast_mul,Nat.cast_ofNat,div_div]
  rw [mul_comm]

theorem coreExpectation_append (l m : List Packet) (f : PacketCore → ℝ) :
    coreExpectation (l ++ m) f = coreExpectation l f + coreExpectation m f := by
  simp [coreExpectation,expectation,List.map_append,List.sum_append]

theorem coreExpectation_half (l : List Packet) (f : PacketCore → ℝ) :
    coreExpectation (l.map halfCVY) f = coreExpectation l (f ∘ doubleAlice) / 2 := by
  have h (x : Packet) : mass (halfCVY x).2.2.2 * f (getCore (halfCVY x)) =
      (1/2 : ℝ) * (mass x.2.2.2 * f (doubleAlice (getCore x))) := by
    rw [mass_half,getCore_half]
    ring
  simp only [coreExpectation,expectation,List.map_map,Function.comp_def,h,List.sum_map_mul_left]
  ring

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {e k m s : ℕ} (P : Vector (ZMod 2) (e+1))
variable [Fact (Irreducible (Modulus P))] [Fact (Modulus P).Monic]
  [Fact ((Modulus P).natDegree = e)]
variable {R : Type} [Fintype R] {V : Views k R}

local notation "F₀" => K P

theorem combine_core_expectations (T : Reparam F₀ k m)
    (p : PMF R) (ξ : PMF (Fin k)) (loc : Fin k → Point F₀ m) (hm : 0 < m) (hs : 0 < s)
    (cv short : List Packet) (pre : BitTest F₀ k m s → PacketCore)
    (core : CombinedTest V F₀ m s → PacketCore)
    (hWire : ∀ t, doubleAlice (pre t) = core (reparamCombined (V := V) P T (.inl t)))
    (hCVY : ∀ f : PacketCore → ℝ, coreExpectation cv f =
      bitRealExpect (testLaw ξ loc hm hs) (f ∘ pre))
    (hShort : ∀ f : PacketCore → ℝ, coreExpectation short f =
      bitRealExpect p (fun r => 𝔼 j : Fin (V.width r), f (core (.inr ⟨r,j⟩))) / 2)
    (f : PacketCore → ℝ) :
    coreExpectation (cv.map halfCVY ++ short) f =
      bitRealExpect ((combinedLaw V p ξ loc hm hs).map (reparamCombined (V := V) P T))
        (f ∘ core) := by
  rw [coreExpectation_append,coreExpectation_half,hCVY,hShort,
    bitRealExpect_map,combinedLaw,bitRealExpect_fair]
  simp only [ite_true,Bool.false_eq_true,ite_false,bitRealExpect_map,bitRealExpect_bind,
    bitRealExpect_uniform,Function.comp_apply]
  have he : (f ∘ doubleAlice) ∘ pre =
      ((f ∘ core) ∘ reparamCombined (V := V) P T) ∘ Sum.inl := by
    funext t
    exact congrArg f (hWire t)
  rw [he]
  change _ = (_ + bitRealExpect p (fun r => 𝔼 j : Fin (V.width r), f (core (.inr ⟨r,j⟩)))) / 2
  ring

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.combine_core_expectations
