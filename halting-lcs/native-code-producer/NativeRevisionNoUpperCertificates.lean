import NativeRevisionNoNegativeCertCore
import NativeRevisionConsequencesActualTrace
import NativeHaltingLCSComputability

/-! A sound enumerable certificate predicate for upper trace bounds below
one cannot cover all negative outputs of the actual revised reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HaltingLCS.NativeRevisionNoUpperCertificates

open Nat.Partrec (Code)
open NativeRevisionQuadraticFinal NativeRevisionCompilerAssembly
open NativeRevisionConsequencesActualTrace NativeRevisionConsequencesTraceBackend
open NativeRevisionConsequencesTraceNegative (traceListAverage)
open NativeRevisionNoNegativeCertCore
open NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open ExplicitCompiler (Name)
open Matrix
open scoped Matrix.Norms.L2Operator

theorem no_complete_trace_upper_certificates (ε q : ℝ) (hε : 0 < ε)
    (_hq : ε < q) (hq₁ : q < 1) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ¬ ∃ C : List FinalWord → Prop, REPred C ∧
        (∀ p : RawInput, C (fixedCompiler k p) →
          ∀ d : ℕ, 0 < d → ∀ O : Name → Matrix (Fin d) (Fin d) ℂ,
            (∀ v, ‖O v‖ ≤ 1) →
              ‖(traceListAverage (Decoded (fixedCompiler k p)) O).trace / (d : ℂ)‖ ≤ q) ∧
        (∀ p : RawInput, ¬ halts p → C (fixedCompiler k p)) := by
  obtain ⟨k₁,hk₁,H₁⟩ := actual_quadratic_trilinear ε hε
  obtain ⟨k₂,_,H₂⟩ := theorem_1_revised
  refine ⟨max k₁ k₂,hk₁.trans_le (le_max_left _ _),?_⟩
  intro k hk hCert
  obtain ⟨C,hC,hs,hc⟩ := hCert
  have h₁ := H₁ k ((le_max_left k₁ k₂).trans hk)
  have h₂ := H₂ k ((le_max_right k₁ k₂).trans hk)
  have hOld : Correct (fixedCompiler k) := by
    refine ⟨h₂.1,fun p => ?_⟩
    obtain ⟨hv,N,hy,hn⟩ := h₂.2 p
    exact ⟨hv,N,hy,fun hp => (hn hp).trans (by norm_num)⟩
  let R (z : Code × ℕ) := fixedCompiler k (Encodable.encode z.1,z.2)
  have hR : Computable R :=
    (compiler_computable hOld).comp ((Computable.encode.comp Computable.fst).pair Computable.snd)
  apply no_complete_negative_certificates R hR C hC
  · intro c n hh hcert
    let p : RawInput := (Encodable.encode c,n)
    have hp : halts p := by simpa [p,halts,Denumerable.ofNat_encode] using hh
    obtain ⟨_,N,hy,_⟩ := h₁ p
    let _ := N
    obtain ⟨d,hd,S,_⟩ := hy hp
    obtain ⟨hnorm,hone⟩ := literal_solution_trace_one _ hd S
    have hbound := hs p hcert d hd S.reflection hnorm
    rw [hone,norm_one] at hbound
    exact (not_le_of_gt hq₁) hbound
  · intro c n hn
    exact hc (Encodable.encode c,n) (by simpa [halts,Denumerable.ofNat_encode] using hn)

end HaltingLCS.NativeRevisionNoUpperCertificates

#print axioms HaltingLCS.NativeRevisionNoUpperCertificates.no_complete_trace_upper_certificates
