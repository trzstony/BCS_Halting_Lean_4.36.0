module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireTupleCodes
public import Papers.LowTotalDegree.BCSHalting.BaseMachineRowComputability
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineVerifier
public import Papers.LowTotalDegree.BCSHalting.HaltingCompiledGapOrdered
public import Papers.LowTotalDegree.BCSHalting.ComputableListMap

/-! Exact repeated widths obtained by decoding the actual tagged question
tuple and counting each row's free coordinates. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericRepeatedLayout

open Primrec Encodable Turing FiniteWireTupleCodes
open BaseMachineRowComputability HaltingCompiledGapOrdered
open MatrixMachineVerifier
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks)

def tupleEntries (z : ℕ) : List ℕ :=
  ((decode (α := List ℕ) z).getD []).map (fun a => a.unpair.2)

theorem tupleEntries_rec : Primrec tupleEntries :=
  list_map (option_getD.comp Primrec.decode (const [])) ((snd.comp unpair).comp snd).to₂

private theorem indexed_values (l : List ℕ) : (indexed l).map (fun a => a.unpair.2) = l := by
  apply List.ext_getElem
  · simp [indexed]
  · intro i hi₁ hi₂
    simp only [indexed, List.getElem_map, List.getElem_range, Nat.unpair_pair]
    exact List.getD_eq_getElem _ _ hi₂

theorem tupleEntries_exact {A : Type} [Encodable A] {n : ℕ} (f : Fin n → A) :
    tupleEntries (encode f) = List.ofFn fun i => encode (f i) := by
  unfold tupleEntries
  rw [tuple_code_eq, encodek, Option.getD_some, indexed_values]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def baseWidth (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : ℕ :=
  (machineRow n k hk M p).1.length - 1

theorem baseWidth_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (baseWidth n k hk M) := by
  have h := Computable.list_length.comp (Computable.fst.comp (machineRow_computable n k hk M))
  exact nat_sub.to_comp.comp h (Computable.const 1)

private theorem free_card {X V : Type} [LinearOrder V]
    (D : BaseGame.Layout X V) (x : X) :
    (BaseAffineData.free D x).card = (D.support x).card - 1 :=
  Finset.card_erase_of_mem (BaseAffineData.pivot_mem D x)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 650 in
theorem baseWidth_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (x : MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    baseWidth n k hk M (u, encode x) =
      (BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)).width x := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  have h : (machineRow n k hk M (u, encode x)).1.length = ((ordered R W).letters x).length := by
    calc
      _ = (((ordered R W).letters x).map encode).length :=
        congrArg (fun v : List ℕ × Bool => v.1.length) (machineRow_exact n k hk M u x)
      _ = _ := List.length_map _
  have hd : ((ordered R W).letters x).length = (D.support x).card := (ordered R W).length x
  change (machineRow n k hk M (u, encode x)).1.length - 1 = (BaseAffineData.free D x).card
  rw [h, hd]
  exact (free_card D x).symm

def tupleWidth (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : ℕ :=
  ((tupleEntries p.2).map (fun i => baseWidth n k hk M (p.1, i))).sum

theorem tupleWidth_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (tupleWidth n k hk M) := by
  let A := List Γ × ℕ
  have hL : Computable (fun p : A => tupleEntries p.2) :=
    tupleEntries_rec.to_comp.comp Computable.snd
  have hStep : Computable₂ (fun (p : A) (i : ℕ) => baseWidth n k hk M (p.1, i)) :=
    ((baseWidth_computable n k hk M).comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  exact (list_sum .id).to_comp.comp (ComputableListMap.list_map _ _ 0 hL hStep)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 650 in
theorem tupleWidth_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (r : ℕ) (xs : Fin r → MatrixMachineBase.Row (n + 1)
      (MatrixMachineBase.signedRelators (n + 1)
        (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    tupleWidth n k hk M (u, encode xs) =
      (RepeatedAffineData.data (BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u))
        r).width xs := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  change ((tupleEntries (encode xs)).map (fun i => baseWidth n k hk M (u, i))).sum =
    ∑ i : Fin r, (BaseAffineData.data D).width (xs i)
  rw [tupleEntries_exact, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => baseWidth_exact n k hk M u (xs i))

end Papers.LowTotalDegree.BCSHalting.NumericRepeatedLayout
