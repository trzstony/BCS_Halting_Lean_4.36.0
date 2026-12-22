module

public import Papers.LowTotalDegree.BCSHalting.NumericMachineWireData
public import Papers.LowTotalDegree.BCSHalting.NumericLocalAddressComputability

/-! Computability of the ordered machine wire table and its positive rows. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericMachineWireComputability

open Primrec Encodable Turing
open NumericMachineWireRows NumericComparisonShift NumericComparisonSimpleLabels
open NumericLocalAddressComputability NumericVerifierIndices NumericVerifierMass
open NumericRepeatedLayout NumericRepetitionCount PrimitiveGaussianCodes
open RationalComparisonRows NumericWireCode

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] in
theorem cmpVar_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (cmpVar e n k hk M) := by
  let A := List Γ × ℕ × ℕ
  have hu : Computable (fun p : A => p.1) := Computable.fst
  have hs : Computable (fun p : A => p.2.1) := Computable.fst.comp Computable.snd
  have hJ : Computable (fun p : A => p.2.2) := Computable.snd.comp Computable.snd
  have h₀ := (cmpFirst_computable n k hk M).comp (hu.pair hJ)
  have h₁ := (cmpSecond_computable e n k hk M).comp (hu.pair hJ)
  have h₂ := cmpThird_rec.to_comp.comp hJ
  have hcond : Primrec (fun p : Bool × ℕ × ℕ => bif p.1 then p.2.1 else p.2.2) :=
    Primrec.cond fst (fst.comp snd) (snd.comp snd)
  have hEq (j : ℕ) := Primrec.beq.to_comp.comp hs (Computable.const j)
  apply (hcond.to_comp.comp ((hEq 0).pair (h₀.pair
    (hcond.to_comp.comp ((hEq 1).pair (h₁.pair h₂)))))).of_eq
  intro p
  simp [cmpVar, Bool.cond_eq_ite]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] in
theorem tapeVar_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (C : RatCode) : Computable (tapeVar e n k hk M C) := by
  let A := (List Γ × ℕ) × ℕ
  have hu : Computable (fun p : A => p.1.1) := Computable.fst.comp Computable.fst
  have hs : Computable (fun p : A => p.1.2) := Computable.snd.comp Computable.fst
  have hJ : Computable (fun p : A => p.2) := Computable.snd
  have hX := (fst.comp unpair).to_comp.comp hJ
  have hc := (cmpVar_computable e n k hk M).comp (hu.pair (hs.pair hJ))
  have hw := (tupleWidth_computable n k hk M).comp (hu.pair hX)
  have hr := (copies_computable n k hk M C).comp hu
  have hL := (leftLocal_rec e).to_comp.comp (hw.pair (hJ.pair hs))
  have hR := (rightLocal_rec e).to_comp.comp (hr.pair (hJ.pair hs))
  exact choose_computable hc.to₂ (choose_computable hL.to₂ hR.to₂).to₂

omit [CharP F 2] in
theorem numericRow_computable (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (numericRow e T n k hk M C) := by
  let A := List Γ × ℕ
  have hu : Computable (fun p : A => p.1) := Computable.fst
  have hj : Computable (fun p : A => p.2) := Computable.snd
  have hl (i : ℕ) := (tapeVar_computable e n k hk M C).comp ((hu.pair (Computable.const i)).pair hj)
  exact (hl 0).pair ((hl 1).pair ((hl 2).pair ((tapeParity_computable e T n k hk M).pair
    (tapeMass_computable e n k hk M C))))

omit [CharP F 2] in
theorem rows_computable (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (rows e T n k hk M C) :=
  ComputableListMap.list_map _ _ 0 (tapeIndexCodes_computable e n k hk M C)
    (numericRow_computable e T n k hk M C).to₂

omit [CharP F 2] in
theorem positiveRows_computable (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (positiveRows e T n k hk M C) := by
  have h : Primrec (fun L : List RowCode => L.filter positive) :=
    PrecisionGateComputability.filter_rec _ _ .id (positive_rec.comp snd).to₂
  exact h.to_comp.comp (rows_computable e T n k hk M C)

end Papers.LowTotalDegree.BCSHalting.NumericMachineWireComputability
