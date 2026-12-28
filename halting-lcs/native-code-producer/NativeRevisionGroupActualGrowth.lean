import NativeRevisionGroupGrowthCore
import NativeRevisionGroupActualGrowthBridge
import NativeRevisionConsequencesActualHamming
import NativeSharedStateBoundReduction

/-! Eventual growth of exact finite group order and marked permutation
degree for the actual explicit quadratic ternary lists. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeRevisionGroupActualGrowth
open NativeRevisionGroupSplit NativeRevisionGroupSplit.Search
open NativeRevisionGroupFinalWire (wire wire_rec wire_valid nameOrdinal extract_triples satisfy_relators)
open NativeRevisionQuadraticFinal
open NativeRevisionCompilerAssembly
open NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord NameWord encodeName)
open NativeFinalListGame (decodeName decode ValidEncodedRow)
open ExplicitCompiler (Name)
open OrderedEmitValue (literalNameAt)
open Papers.LowTotalDegree.BCSHalting HaltingMarkerRepresentation
open NativeRevisionConsequencesActualHamming
open NativeRevisionConsequencesTraceHammingMatrix
open Nat.Partrec (Code)
open scoped BigOperators
noncomputable section

theorem actual_group_and_permutation_growth (B : ℕ → ℕ) (hB : Computable B) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ N : ℕ, ∀ n ≥ N, ∃ p : RawInput,
      halts p ∧ FinalBitLength (fixedCompiler k p) ≤ n ∧
      finiteQuotient (wire (fixedCompiler k p)).2.1 (wire (fixedCompiler k p)).2.2 ∧
      (∀ {Q : Type} [Fintype Q] [Group Q] (u : ℕ → Q),
        (∀ r ∈ (wire (fixedCompiler k p)).2.1, ev u r = 1) →
        ev u (wire (fixedCompiler k p)).2.2 ≠ 1 → B n < Fintype.card Q) ∧
      (∀ {P : Type} [Fintype P] (u : ℕ → Equiv.Perm P),
        (∀ r ∈ (wire (fixedCompiler k p)).2.1, ev u r = 1) →
        ev u (wire (fixedCompiler k p)).2.2 ≠ 1 → B n < Fintype.card P) := by
  obtain ⟨k₁,hk₁,H⟩ := theorem_1_revised
  obtain ⟨k₂,_,HH⟩ := actual_quadratic_hamming (1/4) (by norm_num)
  refine ⟨max k₁ k₂,lt_of_lt_of_le hk₁ (le_max_left _ _),?_⟩
  intro k hk
  have hk1 := (le_max_left k₁ k₂).trans hk
  have hk2 := (le_max_right k₁ k₂).trans hk
  let U (z : Code × ℕ) : RawInput := (Encodable.encode z.1,z.2)
  have hU : Computable U := (Computable.encode.comp Computable.fst).pair Computable.snd
  let R (z : Code × ℕ) := fixedCompiler k (U z)
  have hR : Computable R := (compiler_computable
    ⟨(H k hk1).1,fun p => by
      obtain ⟨hv,N,hy,hn⟩ := (H k hk1).2 p
      exact ⟨hv,N,hy,fun hp => (hn hp).trans (by norm_num)⟩⟩).comp hU
  have hy (c : Code) (m : ℕ) (hm : (Code.eval c m).Dom) :
      finiteQuotient (wire (R (c,m))).2.1 (wire (R (c,m))).2.2 := by
    have hp : halts (U (c,m)) := by simpa [halts,U,Denumerable.ofNat_encode] using hm
    obtain ⟨N',hY,hN⟩ := HH k hk2 (U (c,m))
    obtain ⟨d,hd,P,J,hJ,hfree,hS,hC,hRow,hProd⟩ := hY hp
    let _ : Nonempty (Fin d × Bool) := ⟨(⟨0,hd⟩,false)⟩
    exact positive_wire _ P J hJ hfree hS hC hRow hProd
  have hn (c : Code) (m : ℕ) (hm : ¬ (Code.eval c m).Dom) :
      ¬ AcceptsRaw (wire (R (c,m))) := by
    obtain ⟨N',_,hN⟩ := HH k hk2 (U (c,m))
    have hp : ¬ halts (U (c,m)) := by simpa [halts,U,Denumerable.ofNat_encode] using hm
    exact no_group_from_hamming _ ((H k hk1).2 (U (c,m))).1 (by norm_num) (hN hp)
  obtain ⟨N,Hg⟩ := eventual_group_and_perm_growth R hR FinalBitLength finalBitLength_computable
    wire wire_rec.to_comp 5 (fun c m => wire_valid (R (c,m))) hy hn B hB
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨c,m,hh,hl,hq,hg,hp⟩ := Hg n hn
  exact ⟨U (c,m),by simpa [halts,U,Denumerable.ofNat_encode] using hh,hl,hq,hg,hp⟩

/-- The lower bounds apply to all assignments of the original actual
decoded ternary list, with precisely the order/commutation hypotheses
from the finite group and fixed-point-free permutation corollaries. -/
theorem actual_group_order_growth (B : ℕ → ℕ) (hB : Computable B) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ N : ℕ, ∀ n ≥ N, ∃ p : RawInput,
      halts p ∧ FinalBitLength (fixedCompiler k p) ≤ n ∧
      ∀ {Q : Type} [Fintype Q] [Group Q] (P : Name → Q) (J : Q),
        J ≠ 1 → J*J=1 → (∀ v, P v*P v=1) →
        (∀ v, Commute (P v) J) →
        (∀ (i : Fin (Decoded (fixedCompiler k p)).length) s t,
          Commute (P (literalNameAt ((Decoded (fixedCompiler k p))[i.val]'i.isLt) s))
            (P (literalNameAt ((Decoded (fixedCompiler k p))[i.val]'i.isLt) t))) →
        (∀ i : Fin (Decoded (fixedCompiler k p)).length,
          P ((Decoded (fixedCompiler k p))[i.val]'i.isLt).a *
          P ((Decoded (fixedCompiler k p))[i.val]'i.isLt).b *
          P ((Decoded (fixedCompiler k p))[i.val]'i.isLt).c =
            if ((Decoded (fixedCompiler k p))[i.val]'i.isLt).rhs then J else 1) →
        B n < Fintype.card Q := by
  obtain ⟨k₀,hk₀,H⟩ := actual_group_and_permutation_growth B hB
  refine ⟨k₀,hk₀,?_⟩
  intro k hk
  obtain ⟨N,Hn⟩ := H k hk
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨p,hp,hl,_,hg,_⟩ := Hn n hn
  refine ⟨p,hp,hl,?_⟩
  intro Q _ _ P J hm hJ hS hC hRow hP
  apply hg (fromAssignment P J) (exact_solution_wire _ P J hJ hS hC hRow hP)
  simpa [wire,ev,letter] using hm

theorem actual_permutation_degree_growth (B : ℕ → ℕ) (hB : Computable B) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ N : ℕ, ∀ n ≥ N, ∃ p : RawInput,
      halts p ∧ FinalBitLength (fixedCompiler k p) ≤ n ∧
      ∀ {Q : Type} [Fintype Q] [Nonempty Q] (P : Name → Equiv.Perm Q) (J : Equiv.Perm Q),
        (∀ x, J x ≠ x) → J*J=1 → (∀ v, P v*P v=1) →
        (∀ v, Commute (P v) J) →
        (∀ (i : Fin (Decoded (fixedCompiler k p)).length) s t,
          Commute (P (literalNameAt ((Decoded (fixedCompiler k p))[i.val]'i.isLt) s))
            (P (literalNameAt ((Decoded (fixedCompiler k p))[i.val]'i.isLt) t))) →
        (∀ i : Fin (Decoded (fixedCompiler k p)).length,
          P ((Decoded (fixedCompiler k p))[i.val]'i.isLt).a *
          P ((Decoded (fixedCompiler k p))[i.val]'i.isLt).b *
          P ((Decoded (fixedCompiler k p))[i.val]'i.isLt).c =
            if ((Decoded (fixedCompiler k p))[i.val]'i.isLt).rhs then J else 1) →
        B n < Fintype.card Q := by
  obtain ⟨k₀,hk₀,H⟩ := actual_group_and_permutation_growth B hB
  refine ⟨k₀,hk₀,?_⟩
  intro k hk
  obtain ⟨N,Hn⟩ := H k hk
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨p,hp,hl,_,_,hg⟩ := Hn n hn
  refine ⟨p,hp,hl,?_⟩
  intro Q _ _ P J hm hJ hS hC hRow hP
  apply hg (fromAssignment P J) (exact_solution_wire _ P J hJ hS hC hRow hP)
  have hne : J ≠ 1 := fun he =>
    hm (Classical.choice inferInstance) (by rw [he]; rfl)
  simpa [wire,ev,letter] using hne


#print axioms actual_group_and_permutation_growth
#print axioms actual_group_order_growth
#print axioms actual_permutation_degree_growth
end
end HaltingLCS.NativeRevisionGroupActualGrowth
