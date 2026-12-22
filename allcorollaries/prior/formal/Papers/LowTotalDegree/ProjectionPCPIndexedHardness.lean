module

public import Papers.LowTotalDegree.ProjectionPCPNativeHardness
public import Papers.LowTotalDegree.ProjectionPCPIndexedWireIso
import Mathlib.Tactic

/-! The NP promise uses the actual binary indexed projection table.
Relabeling is uniform and preserves the raw table game on all strategies. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPIndexedHardness

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity QuantumParallelRepetition
open ProjectionPCPIndexedWire ProjectionPCPIndexedWireIso ProjectionPCPShortXORInputs
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeModel
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters ProjectionPCPFieldFromFormula
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeVisibleKeys ProjectionPCPShortNativeReadback
open ProjectionPCPShortTables ProjectionPCPNativeTicketTable ProjectionPCPNativeHardness
open ProjectionPCPProjectionPromise ProjectionPCPGap

def indexedProblem : PromiseProblem ProjectionPCPIndexedWire.Wire where
  yes := {t | ∃ h : Valid t, PerfectPolicy (asGame binaryBit t h)}
  no := {t | ∃ h : Valid t, entangledValue (asGame binaryBit t h) ≤ 1 - absGap}
  disjoint := by
    rw [Set.disjoint_left]
    rintro t ⟨h, hyes⟩ ⟨h', hno⟩
    have he : entangledValue (asGame binaryBit t h') = 1 := perfect_value_one _ hyes
    linarith [absGap_pos]

section NativeModel

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)
  (v : Vector Bit (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
  [Fact (Irreducible (Modulus v))]

local notation "N" => size φ
local notation "F" => AdjoinRoot (Modulus v)

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

local notation "BAS" => ProjectionPCPCompactNativeModel.basis φ v hm hd
local notation "C" => config φ v hm hd hφ h₃
local notation "RD" => ProjectionPCPCompactNativeModel.read φ v hm hd
local notation "H1" => read_one φ v hm hd
local notation "INNER" => ProjectionPCPShortChosenGame.chosen_inner N (size_gt_two φ hφ)
local notation "SIGN" => formulaSigns (formula φ) (width φ h₃)
local notation "E" => ProjectionPCPCompactNativeModel.labels φ v hm hd
local notation "W" => word φ v hm hd

set_option maxHeartbeats 1500000 in
-- The packed and indexed tables share the same finite support and exact numerators.
theorem indexed_bounds (ts : Tickets) (h : ts.Perm (tickets φ v hm hd hφ h₃)) :
    (φ.Satisfiable → fromWire (table ts) ∈ indexedProblem.yes) ∧
    (gamma₀ ≤ φ.unsatVal → fromWire (table ts) ∈ indexedProblem.no) := by
  have hs := encoded_support BAS C RD INNER H1 SIGN E W ts h
  let I := emittedIso φ v hm hd hφ h₃ ts h
  let J := exactSupportIso binaryBit
    (aliceKey BAS C RD INNER H1 SIGN E W) (bobKey BAS C RD INNER H1 SIGN E W)
    (actualColumn BAS C RD INNER H1 SIGN) ts hs (emitted_valid φ v hm hd hφ h₃ ts h)
  constructor
  · intro ht
    exact ⟨_, J.perfect_iff.mp (I.perfect_iff.mp (compact_perfect φ v hm hd hφ h₃ ht))⟩
  · intro ht
    refine ⟨_, J.value_eq ▸ I.value_eq ▸ (compact_gap φ v hm hd hφ h₃).trans ?_⟩
    apply sub_le_sub_left
    unfold absGap ProjectionPCPShortGap.gap
    exact div_le_div_of_nonneg_right ht (by unfold BCSHalting.sharpBlockConstant; positivity)

end NativeModel

def emittedIndexed (emit : CNF ℕ → Tickets) (φ : CNF ℕ) : ProjectionPCPIndexedWire.Wire :=
  fromWire (table (emit φ))

theorem emittedIndexed_polytime (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) :
    ComputableInPolyTime (emittedIndexed emit) encCNF encoding :=
  (fromWire_polytime.comp table_polytime).comp ht

theorem emittedIndexed_correct (emit : CNF ℕ → Tickets) (hex : ExactEmitter emit) :
    (∀ φ ∈ (NonemptyGap (1 - gamma₀)).yes, emittedIndexed emit φ ∈ indexedProblem.yes) ∧
    (∀ φ ∈ (NonemptyGap (1 - gamma₀)).no, emittedIndexed emit φ ∈ indexedProblem.no) := by
  constructor
  · intro φ hYes
    have hy := hYes.1
    rw [yes_GapExactThreeSAT] at hy
    have hφ : 0 < φ.length := List.length_pos_of_ne_nil hYes.2
    obtain ⟨v, hm, hd, hi, h⟩ := hex φ hφ hy.1
    let _ := hi
    exact (indexed_bounds φ hφ hy.1 v hm hd (emit φ) h).1 hy.2
  · intro φ hNo
    have hg : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
    obtain ⟨h₃, hbound⟩ := (mem_no_GapExactThreeSAT hg).mp hNo.1
    have hφ : 0 < φ.length := List.length_pos_of_ne_nil hNo.2
    obtain ⟨v, hm, hd, hi, h⟩ := hex φ hφ h₃
    let _ := hi
    exact (indexed_bounds φ hφ h₃ v hm hd (emit φ) h).2 (by linarith)

theorem indexed_npHard_of_exact_emitter (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit) :
    PromiseProblem.NPHard encoding indexedProblem := by
  apply nonempty_gap_npHard.trans
  exact ⟨emittedIndexed emit, emittedIndexed_polytime emit ht,
    (emittedIndexed_correct emit hex).1, (emittedIndexed_correct emit hex).2⟩

theorem takes_logarithmic_questions (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) :
    ∃ A D : ℕ, ∀ φ : CNF ℕ,
      let u := fromWire (table (emit φ))
      let B := Nat.size A + D * (Nat.log2 (encCNF φ).length + 1)
      (∀ x : Alice u, (encNat x.val).length ≤ B) ∧
        (∀ y : Bob u, (encNat y.val).length ≤ B) := by
  have htable := table_polytime.comp ht
  obtain ⟨A, D, hb⟩ := htable.polyBounded_length.exists_le
  refine ⟨A, D, fun φ => ?_⟩
  let N := (encCNF φ).length
  let t := table (emit φ)
  let B := Nat.size A + D * (Nat.log2 N + 1)
  have hrows : t.2.length ≤ A * (N + 1) ^ D :=
    (length_le_length_encList ticketEncoding t.2).trans
      ((length_le_encPair_right (enc₁ := encNat) (enc₂ := ticketsEncoding) t).trans (hb φ))
  have hb' : Nat.clog 2 t.2.length ≤ B := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hbase : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have hpow := Nat.pow_le_pow_left hbase D
    rw [← pow_mul, Nat.mul_comm] at hpow
    calc
      t.2.length ≤ A * (N + 1) ^ D := hrows
      _ ≤ 2 ^ Nat.size A * 2 ^ (D * (Nat.log2 N + 1)) :=
        Nat.mul_le_mul (Nat.lt_size_self A).le hpow
      _ = 2 ^ B := by rw [pow_add]
  exact ⟨fun x => (alice_length t x).trans hb', fun y => (bob_length t y).trans hb'⟩

end Papers.LowTotalDegree.ProjectionPCPIndexedHardness
