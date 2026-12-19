module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeCompact
public import Papers.LowTotalDegree.ProjectionPCPCompactThresholds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic

/-! Native promise reductions for the folded XOR and Bell output, with
parameters chosen once. The only source-compiler premise is the exact
polynomial-time private-ticket enumeration. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeHardness

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity
open BCSHalting.ThreePlayerXORNative ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel
open ProjectionPCPFoldNativeTable ProjectionPCPFoldNativeValues ProjectionPCPFoldNativeCompact
open ProjectionPCPFoldAmplification ProjectionPCPNativeHardness ProjectionPCPGap
open ProjectionPCPFoldNativeBounds
open ProjectionPCPNativeTicketTable ProjectionPCPCompactThresholds

def xorProblem (ε η : ℝ) (h : 2 * ε + η < 1) : PromiseProblem NormalizedWire where
  yes := {w | Normalized w ∧ HasClassical w (1 - ε)}
  no := {w | Normalized w ∧ BddAbove (nativeBiasSet w) ∧ nativeXorValue w ≤ (1 + η) / 2}
  disjoint := by
    rw [Set.disjoint_left]
    intro w hy hn
    have hy' := HasClassical.le_nativeXor hy.2 hn.2.1
    linarith [hn.2.2]

def bellProblem (ε η : ℝ) (h : 2 * ε + η < 1) : PromiseProblem NormalizedWire where
  yes := {w | Normalized w ∧ 1 - 2 * ε ≤ nativeBellValue w}
  no := {w | Normalized w ∧ nativeBellValue w ≤ η}
  disjoint := by
    rw [Set.disjoint_left]
    intro w hy hn
    linarith [hy.2, hn.2]

theorem exists_native_compiler (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    ∃ enc : CNF ℕ → NormalizedWire,
      ComputableInPolyTime enc encCNF nativeOutputEncoding ∧
      (∀ φ ∈ (NonemptyGap (1 - gamma₀)).yes,
        Normalized (enc φ) ∧ BddAbove (nativeBiasSet (enc φ)) ∧
          HasClassical (enc φ) (1 - ε) ∧
          1 - 2 * ε ≤ nativeBellValue (enc φ)) ∧
      ∀ φ ∈ (NonemptyGap (1 - gamma₀)).no,
        Normalized (enc φ) ∧ BddAbove (nativeBiasSet (enc φ)) ∧
        nativeBellValue (enc φ) ≤ η ∧ nativeXorValue (enc φ) ≤ (1 + η) / 2 := by
  obtain ⟨p, k, hp, hpe, hp₁, hk, hrep⟩ := choose_parameters absGap_pos hε hη h
  obtain ⟨K⟩ := fixedKernel_exists k (1 - 2 * p)
  let enc (φ : CNF ℕ) := foldTable k (kernelRows K) (table (emit φ))
  refine ⟨enc, (foldTickets_polytime k (kernelRows K)).comp ht, ?_, ?_⟩
  · intro φ hyes
    have hy := hyes.1
    rw [yes_GapExactThreeSAT] at hy
    have hn : 0 < φ.length := List.length_pos_of_ne_nil hyes.2
    obtain ⟨v, hm, hd, hi, he⟩ := hex φ hn hy.1
    let _ := hi
    have hr := folded_compact_native φ hn hy.1 v hm hd (emit φ) he k p K ε η
      hp hpe hp₁ hη.le hrep
    exact ⟨hr.1, hr.2.1, hr.2.2.1 hy.2⟩
  · intro φ hno
    have hγ : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
    have h₃ := ((mem_no_GapExactThreeSAT hγ).mp hno.1).1
    have hn : 0 < φ.length := List.length_pos_of_ne_nil hno.2
    obtain ⟨v, hm, hd, hi, he⟩ := hex φ hn h₃
    let _ := hi
    have hr := folded_compact_native φ hn h₃ v hm hd (emit φ) he k p K ε η
      hp hpe hp₁ hη.le hrep
    exact ⟨hr.1, hr.2.1, hr.2.2.2 hno⟩

theorem xor_npHard_of_exact (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    PromiseProblem.NPHard nativeOutputEncoding (xorProblem ε η h) := by
  obtain ⟨enc, htime, hp, hn⟩ := exists_native_compiler emit ht hex ε η hε hη h
  exact nonempty_gap_npHard.trans
    ⟨enc, htime, fun φ hy => ⟨(hp φ hy).1, (hp φ hy).2.2.1⟩,
      fun φ hno => ⟨(hn φ hno).1, (hn φ hno).2.1, (hn φ hno).2.2.2⟩⟩

theorem bell_npHard_of_exact (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    PromiseProblem.NPHard nativeOutputEncoding (bellProblem ε η h) := by
  obtain ⟨enc, htime, hp, hn⟩ := exists_native_compiler emit ht hex ε η hε hη h
  exact nonempty_gap_npHard.trans
    ⟨enc, htime, fun φ hy => ⟨(hp φ hy).1, (hp φ hy).2.2.2⟩,
      fun φ hno => ⟨(hn φ hno).1, (hn φ hno).2.2.1⟩⟩

def estimateValue (bell : Bool) (w : NormalizedWire) : ℝ :=
  if bell then nativeBellValue w else nativeXorValue w

/-- One query to an estimator for normalized wires, followed by a
polynomial-time comparison with a fixed rational cutoff. -/
def HasEstimateReduction (bell : Bool) (est : ℝ → ℝ → Prop) : Prop :=
  ∃ (enc : CNF ℕ → NormalizedWire) (q : ℚ),
    ComputableInPolyTime enc encCNF nativeOutputEncoding ∧
    ∀ app : NormalizedWire → ℚ,
      (∀ w, Normalized w → est (estimateValue bell w) (app w : ℝ)) →
      (NonemptyGap (1 - gamma₀)).SolvedBy (fun φ => decide (q < app (enc φ))) ∧
      (ComputableInPolyTime app nativeOutputEncoding encRat →
        ComputableInPolyTime (fun φ => decide (q < app (enc φ))) encCNF encBool)

theorem estimate_reduction (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (bell : Bool) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1)
    (est : ℝ → ℝ → Prop) (q : ℚ)
    (cut : EstimatesSeparate (if bell then η else (1 + η) / 2)
      (if bell then 1 - 2 * ε else 1 - ε) est q) :
    HasEstimateReduction bell est := by
  obtain ⟨enc, htime, hY, hN⟩ := exists_native_compiler emit ht hex ε η hε hη h
  refine ⟨enc, q, htime, fun app happ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro φ hy
    obtain ⟨hnorm, hb, hcl, hBell⟩ := hY φ hy
    have hhi : (if bell then 1 - 2 * ε else 1 - ε) ≤ estimateValue bell (enc φ) := by
      cases bell
      · exact hcl.le_nativeXor hb
      · exact hBell
    apply decide_eq_true
    exact_mod_cast cut.1 _ _ hhi (happ _ hnorm)
  · intro φ hn
    obtain ⟨hnorm, hb, hBell, hXor⟩ := hN φ hn
    have hlo : estimateValue bell (enc φ) ≤ (if bell then η else (1 + η) / 2) := by
      cases bell
      · exact hXor
      · exact hBell
    apply decide_eq_false
    exact not_lt_of_ge (by exact_mod_cast (cut.2 _ _ hlo (happ _ hnorm)).le)
  · intro hApp
    exact ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const q) (hApp.comp htime)

theorem xor_additive_of_exact (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (d : ℝ) (hd : 0 ≤ d) (h : d < 1 / 4) : HasEstimateReduction false (fun v z => |z - v| ≤ d) := by
  obtain ⟨ε, η, q, hε, hη, hp, hc⟩ := xor_additive d hd h
  exact estimate_reduction emit ht hex false ε η hε hη hp _ q hc

theorem xor_one_sided_of_exact (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (r : ℝ) (hr : 1 ≤ r) (h : r < 2) :
    HasEstimateReduction false (fun v z => v / r ≤ z ∧ z ≤ v) := by
  obtain ⟨ε, η, q, hε, hη, hp, hc⟩ := xor_one_sided r hr h
  exact estimate_reduction emit ht hex false ε η hε hη hp _ q hc

theorem bell_additive_of_exact (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (d : ℝ) (hd : 0 ≤ d) (h : d < 1 / 2) : HasEstimateReduction true (fun v z => |z - v| ≤ d) := by
  obtain ⟨ε, η, q, hε, hη, hp, hc⟩ := bell_additive d hd h
  exact estimate_reduction emit ht hex true ε η hε hη hp _ q hc

theorem bell_two_sided_of_exact (emit : CNF ℕ → Tickets)
    (ht : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit)
    (r : ℝ) (hr : 1 ≤ r) : HasEstimateReduction true (fun v z => v / r ≤ z ∧ z ≤ r * v) := by
  obtain ⟨ε, η, q, hε, hη, hp, hc⟩ := bell_two_sided r hr
  exact estimate_reduction emit ht hex true ε η hε hη hp _ q hc

end Papers.LowTotalDegree.ProjectionPCPFoldNativeHardness
