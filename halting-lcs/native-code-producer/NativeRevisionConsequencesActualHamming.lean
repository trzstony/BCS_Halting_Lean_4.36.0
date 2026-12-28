import NativeRevisionConsequencesActualTrace
import NativeRevisionConsequencesActualTraceNegative
import NativeRevisionConsequencesTraceHammingMatrix
import NativeRevisionConsequencesTraceHammingList
import NativeRevisionConsequencesTracePermutationFamily

/-! Apply the two signed trace inequalities to arbitrary permutation
assignments of the actual decoded output. The second assignment shifts
only the left name family by J⁻¹. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesActualHamming
open Classical Matrix QuantumParallelRepetition
open ExplicitCompiler OrderedEmitValue
open Papers.LowTotalDegree.BCSHalting
open NativeHaltingLCSSpecification (halts Decoded)
open NativeRevisionQuadraticFinal
open NativeActualRootPackets (RawInput)
open NativeRevisionConsequencesActualTrace
open NativeRevisionConsequencesTraceNegative NativeRevisionConsequencesTraceEmit
open NativeRevisionConsequencesTraceHammingMatrix NativeRevisionConsequencesTraceCore
open NativeRevisionConsequencesTracePermutationFamily
open NativeRevisionConsequencesTraceHammingList
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
theorem actual_quadratic_hamming (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ p : RawInput,
      let out := Decoded (fixedCompiler k p)
      ∃ N' : Nonempty (Fin out.length), let _ := N'
      (halts p → ∃ d, 0 < d ∧ ∃ (P : Name → Equiv.Perm (Fin d × Bool))
        (J : Equiv.Perm (Fin d × Bool)),
        J * J = 1 ∧ (∀ x, J x ≠ x) ∧
        (∀ v, P v * P v = 1) ∧ (∀ v, Commute (P v) J) ∧
        (∀ (i : Fin out.length) s t,
          Commute (P (literalNameAt (out[i.val]'i.isLt) s))
            (P (literalNameAt (out[i.val]'i.isLt) t))) ∧
        ∀ i : Fin out.length, P (out[i.val]'i.isLt).a * P (out[i.val]'i.isLt).b *
          P (out[i.val]'i.isLt).c = if (out[i.val]'i.isLt).rhs then J else 1) ∧
      (¬ halts p → ∀ {N : Type} [Fintype N] [Nonempty N] (A : Name → Equiv.Perm N) (J : Equiv.Perm N),
        hamming 1 J / 2 - ε ≤ ∑ i : Fin out.length, (out.length : ℝ)⁻¹ *
          hamming (A (out[i.val]'i.isLt).a * (A (out[i.val]'i.isLt).b * A (out[i.val]'i.isLt).c))
            (if (out[i.val]'i.isLt).rhs then J else 1)) := by
  obtain ⟨k₀,hk₀,H⟩ := actual_quadratic_trilinear ε hε
  refine ⟨k₀,hk₀,?_⟩
  intro k hk p
  let out := Decoded (fixedCompiler k p)
  obtain ⟨hv,hn,hy,hn'⟩ := H k hk p
  let _ := hn
  refine ⟨hn,?_,?_⟩
  ·
    intro hp
    obtain ⟨d,hd,S,hS⟩ := hy hp
    let row (i : Fin out.length) (s : Fin 3) := literalNameAt (out[i.val]'i.isLt) s
    let b (i : Fin out.length) := (out[i.val]'i.isLt).rhs
    have hprod (i : Fin out.length) :
      S.reflection (row i 0) * S.reflection (row i 1) * S.reflection (row i 2) =
        if b i then -(1 : Matrix (Fin d) (Fin d) ℂ) else 1 := by
      rw [S.row_product i]
      change (ProjectiveLegalRows.signBit (out[i.val]'i.isLt).rhs : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) = if (out[i.val]'i.isLt).rhs then -1 else 1
      cases (out[i.val]'i.isLt).rhs <;> simp [ProjectiveLegalRows.signBit]
    obtain ⟨P,J,hJ,hJfp,hP,hcen,hComm,hProd⟩ :=
      signed_family_lift S.reflection hS (fun v => by
        convert S.involution v using 1 <;> ext i j <;> simp [Matrix.one_apply])
        row b S.row_commute (fun i => by
          convert hprod i using 1 <;> ext x y <;> split <;> simp_all [Matrix.one_apply])
    refine ⟨d,hd,P,J,hJ,hJfp,hP,hcen,hComm,?_⟩
    intro i
    simpa [row,b,literalNameAt] using hProd i
  ·
    intro hp N _ _ A J
    apply trace_to_hamming out ?_ ε A J ((hn' hp).2)
    intro i s
    have hi : i.val < (fixedCompiler k p).length := by simpa [out,Decoded] using i.isLt
    have hvalid := hv ((fixedCompiler k p)[i.val]'hi) (List.getElem_mem _)
    simpa [out,Decoded] using NativeFinalListGame.literal_slot_of_valid _ hvalid s
end
end HaltingLCS.NativeRevisionConsequencesActualHamming
#print axioms HaltingLCS.NativeRevisionConsequencesActualHamming.actual_quadratic_hamming
