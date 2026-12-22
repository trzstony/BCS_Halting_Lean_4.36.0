import NativeGridLiteralTransport
import NativeNumericOperatorComplete
import NativeHaltingDecisionCore
import NativeHaltingLCSComputability

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open NativeHaltingLCSSpecification
open NativeFinalListGame NativeRowSyntax
open NativeActualRootPackets (RawInput)
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition BaseSpectral
open OrderedEmitValue

noncomputable section

theorem distinctRows_of_valid (L : List FinalWord) (h : ∀ r ∈ L, ValidEncodedRow r) :
    DistinctRows (rows L) := by
  intro i s t he
  have hr := numeric_rows_distinct L h _ (List.get_mem _ i)
  obtain ⟨h01,h02,h12⟩ := hr
  fin_cases s <;> fin_cases t <;> first
  | rfl
  | have hn := congrArg Fin.val he
    simp [sendNumeric,atSlot] at hn
    first
    | exact (h01 hn).elim
    | exact (h01 hn.symm).elim
    | exact (h02 hn).elim
    | exact (h02 hn.symm).elim
    | exact (h12 hn).elim
    | exact (h12 hn.symm).elim

def numericOperator (L : List FinalWord) (h : ∀ r ∈ L, ValidEncodedRow r)
    [Nonempty (Fin (Decoded L).length)] {d : ℕ}
    (S : Positive.LiteralSolution (Decoded L) d) : NumericOperatorSolution (rows L) d := by
  let u : Fin (bound (rows L)) → Matrix (Fin d) (Fin d) ℂ :=
    fun y => S.reflection (nameInv L h y).val
  have hsend (i : Fin (rows L).length) (s : Fin 3) :
      u (sendNumeric (rows L) (s,i)) =
        S.reflection (literalNameAt ((Decoded L).get ((rowEquiv L).symm i)) s) := by
    change S.reflection (nameInv L h (sendNumeric (rows L) (s,i))).val = _
    have he := numericSend_eq L h (s,(rowEquiv L).symm i)
    simp only [Equiv.apply_symm_apply] at he
    rw [he,nameInv_numericName]
    rfl
  refine ⟨u,fun y => S.hermitian _,fun y => S.involution _, ?_, ?_⟩
  · intro i s t
    rw [hsend,hsend]
    exact S.row_commute ((rowEquiv L).symm i) s t
  · intro i
    rw [hsend,hsend,hsend]
    have hq : ((Decoded L).get ((rowEquiv L).symm i)).rhs = ((rows L).get i).2.2.2 := by
      rw [decoded_get_eq]
      have he := numeric_get_eq L ((rowEquiv L).symm i)
      rw [Equiv.apply_symm_apply] at he
      rw [he]
      rfl
    have he := S.row_product ((rowEquiv L).symm i)
    rw [show (Decoded L)[((rowEquiv L).symm i).val].rhs = ((rows L).get i).2.2.2 from hq] at he
    have hsign : ((ProjectiveLegalRows.signBit ((rows L).get i).2.2.2 : ℝ) : ℂ) =
        sign ((rows L).get i).2.2.2 := by
      cases ((rows L).get i).2.2.2 <;> norm_num [ProjectiveLegalRows.signBit,sign]
    rwa [hsign] at he

/-- Uniform explicitly listed numeric systems, with the same negative
case and both positive formulations. Numeric repacking is computable;
the separate native-wire hardness theorem keeps the bit-polynomial bound. -/
theorem numeric_promise_reHard_nat {P : ℕ → Prop} (hP : REPred P) :
    ∃ reduce : ℕ → List Row, Computable reduce ∧
      ∀ x, DistinctRows (reduce x) ∧ ∃ h : 0 < (reduce x).length,
        (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (reduce x) d)) ∧
        (P x → ∃ T : Strategy (numericGame (reduce x) h), T.winProbability = 1) ∧
        (¬ P x → entangledValue (numericGame (reduce x) h) ≤ (9135/10000 : ℝ)) := by
  obtain ⟨f,hf⟩ := theorem_1_1
  have hg : Partrec (fun x => (Part.assert (P x) fun _ => Part.some ()).map (fun _ : Unit => (0 : ℕ))) :=
    Partrec.map hP (Computable.const 0).to₂
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  let r (x : ℕ) : RawInput := (Encodable.encode c,x)
  have hr (x : ℕ) : halts (r x) ↔ P x := by
    simp [r,halts,Denumerable.ofNat_encode,hc,Part.assert]
  let out := f ∘ r
  have hout : Computable out :=
    (compiler_computable hf).comp ((Computable.const _).pair Computable.id)
  refine ⟨rows ∘ out,rows_rec.to_comp.comp hout,?_⟩
  intro x
  obtain ⟨hv,N,hyes,hno⟩ := hf.2 (r x)
  let _ : Nonempty (Fin (Decoded (out x)).length) := N
  have hD : DistinctRows (rows (out x)) := distinctRows_of_valid (out x) hv
  refine ⟨hD,numeric_nonempty (out x),?_,?_,?_⟩
  · intro hx
    obtain ⟨d,hd,⟨S⟩⟩ := hyes ((hr x).mpr hx)
    exact ⟨d,hd,⟨numericOperator (out x) hv S⟩⟩
  · intro hx
    obtain ⟨d,hd,⟨S⟩⟩ := hyes ((hr x).mpr hx)
    exact operator_numericPerfect (numericOperator (out x) hv S) _ hD hd
  · intro hx
    have hn := hno (hx ∘ (hr x).mp)
    let G := numericGame (rows (out x)) (numeric_nonempty (out x))
    by_cases hs : (Set.range (Strategy.winProbability (G := G))).Nonempty
    · change sSup _ ≤ _
      refine csSup_le hs ?_
      rintro _ ⟨T,rfl⟩
      let S := numericToOrig (out x) hv T
      have hS := numericToOrig_win (out x) hv T
      have hval : S.winProbability ≤ entangledValue (game (Decoded (out x))) :=
        le_csSup (winProbabilities_bddAbove _) ⟨S,rfl⟩
      exact hS.symm.trans_le (hval.trans hn)
    · unfold entangledValue
      rw [Set.not_nonempty_iff_eq_empty.mp hs,Real.sSup_empty]
      norm_num

end
end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.numeric_promise_reHard_nat
