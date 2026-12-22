module

public import Papers.LowTotalDegree.BCSHalting.NumericBaseOffset
public import Papers.LowTotalDegree.BCSHalting.FiniteWireCodes
public import Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability

/-! The exact ordered free columns of each base affine row. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericBaseFreeColumns

open Primrec Encodable Turing FiniteWireCodes
open NumericBaseOffset BaseMachineRowComputability HaltingCompiledGapOrdered
open MatrixMachineWitness (machineRelators markedWord)
open MatrixMachineVerifier
open PrecisionMachineChecks (checks)

def freeCodes (L : List ℕ) (j : ℕ) : List ℕ := canonicalCodes (L.filter (· != j))

theorem freeCodes_rec : Primrec₂ freeCodes :=
  (canonicalCodes_rec.comp (PrecisionGateComputability.filter_rec _ _ fst
    ((Primrec.not.comp (Primrec.beq.comp snd (snd.comp fst))).to₂))).to₂

private theorem canonical_of_sorted {V : Type} [Encodable V] [LinearOrder V] (s : Finset V)
    (L : List ℕ) (hL : ∀ z, z ∈ L ↔ ∃ a ∈ s, z = encode a)
    (hOrd : ∀ a b : V, a ≤ b → encode a ≤ encode b) :
    canonicalCodes L = s.sort.map encode := by
  have hn₁ : (canonicalCodes L).Nodup :=
    (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)
  have hn₂ : (s.sort.map encode).Nodup := (Finset.sort_nodup _ _).map encode_injective
  have hp : List.Perm (canonicalCodes L) (s.sort.map encode) := by
    apply (List.perm_ext_iff_of_nodup hn₁ hn₂).2
    intro z
    rw [canonicalCodes, List.mem_insertionSort, List.mem_dedup, hL z]
    simp only [List.mem_map, Finset.mem_sort, eq_comm]
  have hs₁ : (canonicalCodes L).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hs₂ : (s.sort.map encode).Pairwise (· ≤ ·) :=
    List.Pairwise.map _ (fun a b hab => hOrd a b hab) (Finset.pairwise_sort _ _)
  exact hp.eq_of_pairwise' hs₁ hs₂

private theorem of_sorted_free {X V : Type}
    [Encodable V] [LinearOrder V] (D : BaseGame.Layout X V) (x : X)
    (L : List ℕ) (hL : ∀ z, z ∈ L ↔ ∃ a ∈ D.support x, z = encode a)
    (hOrd : ∀ a b : V, a ≤ b → encode a ≤ encode b) :
    freeCodes L (encode (BaseAffineData.pivot D x)) =
      List.ofFn (fun i => encode (BaseAffineData.var D x i).val) := by
  let s := BaseAffineData.free D x
  have hFree (z : ℕ) :
      z ∈ L.filter (· != encode (BaseAffineData.pivot D x)) ↔ ∃ a ∈ s, z = encode a := by
    simp only [List.mem_filter, bne_iff_ne, hL]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      apply Exists.intro a
      exact ⟨Finset.mem_erase.mpr ⟨fun e => hn (congrArg encode e), ha⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp ha
      exact ⟨⟨a, hm, rfl⟩, fun he => hn (encode_injective he)⟩
  unfold freeCodes
  rw [canonical_of_sorted s _ hFree hOrd, List.ofFn_eq_map]
  have h := congrArg (List.map encode) (Finset.listMap_orderEmbOfFin_finRange s rfl)
  have hvar : (fun i : Fin s.card => encode (BaseAffineData.var D x i).val) =
      fun i => encode (s.orderEmbOfFin rfl i) := by
    funext i
    change encode ((s.orderIsoOfFin rfl i).val) = _
    rw [Finset.coe_orderIsoOfFin_apply]
  rw [hvar]
  simpa only [List.map_map, Function.comp_def] using h.symm

private theorem mem_of_toFinset {V : Type} [DecidableEq V] {l : List V}
    {s : Finset V} (h : l.toFinset = s) (y : V) : y ∈ l ↔ y ∈ s := by
  subst s
  exact List.mem_toFinset.symm

private theorem map_support {V : Type} [Encodable V] [DecidableEq V] {l : List V}
    {s : Finset V} (h : l.toFinset = s) (z : ℕ) : z ∈ l.map encode ↔ ∃ a ∈ s, z = encode a := by
  simp only [List.mem_map, mem_of_toFinset h, eq_comm]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def machineFreeCodes (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : List ℕ :=
  freeCodes (machineRow n k hk M p).1 (machinePivot n k hk M p)

theorem machineFreeCodes_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (machineFreeCodes n k hk M) :=
  freeCodes_rec.to_comp.comp (Computable.fst.comp (machineRow_computable n k hk M))
    (machinePivot_computable n k hk M)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 850 in
theorem machineFreeCodes_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (x : MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    machineFreeCodes n k hk M (u, encode x) =
      List.ofFn (fun i => encode (BaseAffineData.var (MatrixMachineBase.layout (n + 1)
        c M u) x i).val) := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  have h := congrArg Prod.fst (machineRow_exact n k hk M u x)
  have hL (z : ℕ) : z ∈ (machineRow n k hk M (u, encode x)).1 ↔
      ∃ a ∈ D.support x, z = encode a :=
    (Iff.of_eq (congrArg (fun l : List ℕ => z ∈ l) h)).trans
      (map_support ((ordered R W).toFinset_eq x) z)
  unfold machineFreeCodes
  rw [machinePivot_exact n k hk M u x]
  exact of_sorted_free D x _ hL (fun _ _ h => h)

end Papers.LowTotalDegree.BCSHalting.NumericBaseFreeColumns
