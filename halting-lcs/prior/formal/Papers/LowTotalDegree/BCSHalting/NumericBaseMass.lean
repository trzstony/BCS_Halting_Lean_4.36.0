module

public import Papers.LowTotalDegree.BCSHalting.NumericBaseAlphabet
public import Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateValidation
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineVerifier
public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion

/-! Compute the unmodified base sampling probability and parity from a
numeric row/variable pair, before tensor repetition. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericBaseMass

open Primrec Encodable Turing
open PrimitiveGaussianCodes (RatCode ratValue denominator zeroCode)
open NumericBaseAlphabet BaseMachineRowComputability BaseCodeRecognition
open HaltingCompiledGapOrdered
open PrecisionMachineChecks (checks)
open MatrixMachineWitness (machineRelators markedWord)

def inverseNat (n : ℕ) : RatCode := (1, 0, n - 1)

theorem inverseNat_rec : Primrec inverseNat :=
  (const 1).pair ((const 0).pair (nat_sub.comp .id (const 1)))

theorem inverseNat_value {n : ℕ} (hn : 0 < n) :
    ratValue (inverseNat n) = (n : ℚ)⁻¹ := by
  have he : denominator (inverseNat n) = n := Nat.sub_add_cancel hn
  unfold ratValue
  rw [he]
  change (1 - 0) / (n : ℚ) = _
  rw [sub_zero, one_div]

def massCode (p : ℕ × List ℕ × ℕ) : RatCode :=
  bif p.2.1.contains p.2.2 then inverseNat (p.1 * p.2.1.length) else zeroCode

theorem massCode_rec : Primrec massCode :=
  Primrec.cond (BaseDynamicChecks.member_rec.comp (fst.comp snd) (snd.comp snd))
    (inverseNat_rec.comp (nat_mul.comp fst (list_length.comp (fst.comp snd)))) (const zeroCode)

theorem massCode_value (N : ℕ) (vs : List ℕ) (y : ℕ) (hN : 0 < N) (hV : 0 < vs.length) :
    ratValue (massCode (N, vs, y)) =
      if vs.contains y then ((N : ℚ) * (vs.length : ℚ))⁻¹ else 0 := by
  unfold massCode
  cases vs.contains y
  · simp [zeroCode, ratValue, denominator]
  · simp only [Bool.cond_true, ite_true]
    rw [inverseNat_value (Nat.mul_pos hN hV), Nat.cast_mul]

private theorem mem_of_toFinset {V : Type} [DecidableEq V] {l : List V}
    {s : Finset V} (h : l.toFinset = s) (y : V) : y ∈ l ↔ y ∈ s := by
  subst s
  exact List.mem_toFinset.symm

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def baseMass (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ × ℕ) : RatCode :=
  massCode ((tapeRows n k hk M p.1).length, (machineRow n k hk M (p.1, p.2.1)).1, p.2.2)

theorem baseMass_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (baseMass n k hk M) := by
  let A := List Γ × ℕ × ℕ
  have hTape : Computable (fun p : A => p.1) := Computable.fst
  have hX : Computable (fun p : A => p.2.1) := Computable.fst.comp Computable.snd
  have hY : Computable (fun p : A => p.2.2) := Computable.snd.comp Computable.snd
  have hN := Computable.list_length.comp ((tapeRows_computable n k hk M).comp hTape)
  have hs := Computable.fst.comp ((machineRow_computable n k hk M).comp (hTape.pair hX))
  exact massCode_rec.to_comp.comp (hN.pair (hs.pair hY))

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 650 in
theorem baseMass_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (x : MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u))
    (y : MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    let D := MatrixMachineBase.layout (n + 1) c M u
    ratValue (baseMass n k hk M (u, encode x, encode y)) = BaseGame.mass D x y ∧
      (machineRow n k hk M (u, encode x)).2 = D.rhs x := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let R := machineRelators (n + 1) c M u
  let W := markedWord (n + 1)
  let D := MatrixMachineBase.layout (n + 1) c M u
  let X := MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
  have hRow : machineRow n k hk M (u, encode x) =
      (((ordered R W).letters x).map encode, D.rhs x) := machineRow_exact n k hk M u x
  have hn : (tapeRows n k hk M u).length = Fintype.card X := by
    rw [(tapeCodes_exact n k hk M u).1, finiteCodes, List.length_map, length_sortedUniv]
  have hSup : ((machineRow n k hk M (u, encode x)).1).length = (D.support x).card := by
    rw [hRow, List.length_map]
    exact (ordered R W).length x
  have hMem : ((machineRow n k hk M (u, encode x)).1).contains (encode y) = true ↔
      y ∈ D.support x := by
    have hList : (machineRow n k hk M (u, encode x)).1 = ((ordered R W).letters x).map encode :=
      congrArg Prod.fst hRow
    rw [List.contains_iff_mem]
    calc
      _ ↔ encode y ∈ ((ordered R W).letters x).map encode :=
        Iff.of_eq (congrArg (fun l : List ℕ => encode y ∈ l) hList)
      _ ↔ y ∈ (ordered R W).letters x := List.mem_map_of_injective encode_injective
      _ ↔ y ∈ D.support x := by
        have hs : ((ordered R W).letters x).toFinset = D.support x :=
          (ordered R W).toFinset_eq x
        exact mem_of_toFinset hs y
  have hN : 0 < (tapeRows n k hk M u).length := by
    rw [hn]
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  have hV : 0 < ((machineRow n k hk M (u, encode x)).1).length := by
    rw [hSup]
    exact Finset.card_pos.mpr (D.nonempty x)
  refine ⟨?_, congrArg Prod.snd hRow⟩
  change ratValue (massCode ((tapeRows n k hk M u).length,
    (machineRow n k hk M (u, encode x)).1, encode y)) = BaseGame.mass D x y
  rw [massCode_value _ _ _ hN hV, hn, hSup]
  unfold BaseGame.mass
  by_cases h : y ∈ D.support x
  · exact (ite_eq_left (hMem.mpr h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right (fun h' => h (hMem.mp h'))).trans (ite_eq_right h).symm

end Papers.LowTotalDegree.BCSHalting.NumericBaseMass
