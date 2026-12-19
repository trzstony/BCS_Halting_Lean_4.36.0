module

public import Papers.LowTotalDegree.BCSHalting.NumericBaseMass
public import Papers.LowTotalDegree.BCSHalting.NumericRepeatedLayout
public import Mathlib.Data.List.MinMax

/-! Exact numeric code of the affine pivot and offset. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericBaseOffset

open Primrec Encodable Turing
open BaseMachineRowComputability HaltingCompiledGapOrdered
open MatrixMachineVerifier
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks)

def maxCode (L : List ℕ) : ℕ := L.foldr max 0

theorem maxCode_rec : Primrec maxCode :=
  list_foldr .id (const 0) ((nat_max.comp fst snd).comp snd).to₂

private theorem maxCode_spec (L : List ℕ) (m : ℕ)
    (hi : m ∈ L) (hB : ∀ x ∈ L, x ≤ m) : maxCode L = m := by
  apply le_antisymm
  · exact List.max_le_of_forall_le L m hB
  · exact List.le_max_of_le' 0 hi le_rfl

private theorem mem_of_toFinset {V : Type} [DecidableEq V] {l : List V}
    {s : Finset V} (h : l.toFinset = s) (y : V) : y ∈ l ↔ y ∈ s := by
  subst s
  exact List.mem_toFinset.symm

private theorem pivot_code_generic {X V : Type}
    [Encodable V] [o : LinearOrder V] (D : BaseGame.Layout X V) (x : X)
    (L : List V) (h : ∀ a, a ∈ L ↔ a ∈ D.support x)
    (hOrder : ∀ a b : V, a ≤ b → encode a ≤ encode b) :
    maxCode (L.map encode) = encode (BaseAffineData.pivot D x) := by
  apply maxCode_spec
  · exact List.mem_map_of_mem ((h _).mpr (BaseAffineData.pivot_mem D x))
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    exact hOrder _ _ (Finset.le_max' _ _ ((h a).mp ha))

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def machinePivot (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : ℕ :=
  maxCode (machineRow n k hk M p).1

theorem machinePivot_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (machinePivot n k hk M) :=
  maxCode_rec.to_comp.comp (Computable.fst.comp (machineRow_computable n k hk M))

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 700 in
theorem machinePivot_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (x : MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    machinePivot n k hk M (u, encode x) =
      encode (BaseAffineData.pivot (MatrixMachineBase.layout (n + 1) c M u) x) := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  have h := congrArg Prod.fst (machineRow_exact n k hk M u x)
  unfold machinePivot
  exact (congrArg maxCode h).trans
    (pivot_code_generic D x ((ordered R W).letters x) (fun y => mem_of_toFinset ((ordered R
      W).toFinset_eq x) y)
      (fun _ _ hab => hab))

def machineOffset (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ × ℕ) : Bool :=
  (p.2.2 == machinePivot n k hk M (p.1, p.2.1)) && (machineRow n k hk M (p.1, p.2.1)).2

theorem machineOffset_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (machineOffset n k hk M) := by
  let A := List Γ × ℕ × ℕ
  have hu : Computable (fun p : A => (p.1, p.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hY : Computable (fun p : A => p.2.2) := Computable.snd.comp Computable.snd
  exact Primrec.and.to_comp.comp
    (Primrec.beq.to_comp.comp hY ((machinePivot_computable n k hk M).comp hu))
    (Computable.snd.comp ((machineRow_computable n k hk M).comp hu))

private theorem offset_generic {X V : Type} [Fintype X] [Fintype V] [Nonempty X]
    [Encodable V] [LinearOrder V] (D : BaseGame.Layout X V) (x : X) (y : V) :
    BaseAffineData.ofBool ((encode y == encode (BaseAffineData.pivot D x)) && D.rhs x) =
      (BaseAffineData.data D).offset x y 0 := by
  by_cases h : y = BaseAffineData.pivot D x
  · simp [h]
  · have he : (encode y == encode (BaseAffineData.pivot D x)) = false :=
      beq_eq_false_iff_ne.mpr (fun hh => h (encode_injective hh))
    simp [he, h, BaseAffineData.ofBool]

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 700 in
theorem machineOffset_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (x : MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u))
    (y : MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    BaseAffineData.ofBool (machineOffset n k hk M (u, encode x, encode y)) =
      (BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)).offset x y 0 := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  have hp := machinePivot_exact n k hk M u x
  have hr := (NumericBaseMass.baseMass_exact n k hk M u x y).2
  unfold machineOffset
  rw [hp, hr]
  exact offset_generic D x y

end Papers.LowTotalDegree.BCSHalting.NumericBaseOffset
