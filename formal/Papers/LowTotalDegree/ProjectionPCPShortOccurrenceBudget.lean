module

public import Papers.LowTotalDegree.ProjectionPCPShortLaw
public import Papers.LowTotalDegree.ProjectionPCPShortRepairAverage
import Mathlib.Tactic

/-! Use an arbitrary finite occurrence law to derive the exact 450Kζ
comparison to Bob's raw bit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortOccurrenceBudget

open Matrix Finset Cslib.Quantum
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortOccurrence
open ProjectionPCPShortRepairChain ProjectionPCPShortRepairAverage ProjectionPCPShortLaw
open BCSHalting.RecoveryTripleDesign BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators ComplexOrder


variable {Name Ω ι κ : Type} {I : Name → Type}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (ρ : Matrix (ι × κ) (ι × κ) ℂ) (occ : Ω → Coordinate I)
    (T : ∀ o : Ω, Partner (occ o).2 → POVM (Fin 4) ι)
    (B : ∀ i, Point (I i) Bit → POVM Bit κ)
    (P : ∀ i : Name, POVM (Point (I i) Bit → Bit) ι)
    (Q : ∀ i : Name, POVM (Point (I i) Bit → Bit) κ)

def repairRawAt (o : Ω) : ℝ :=
  totalRaw ρ (occ o).2 (T o) (B (occ o).1)

def pairAt (o : Ω) : ℝ := pair ρ (P (occ o).1) (Q (occ o).1)

def pointAt (o : Ω) : ℝ := meanPoint ρ (B (occ o).1) (P (occ o).1)

def repairErrorAt (o : Ω) : ℝ := decoded ρ (P (occ o).1) (B (occ o).1) (occ o).2

theorem occurrence_450 (μ : Average Ω) (hρ : ρ.PosSemidef)
    (hcard : ∀ i, 2 ≤ Fintype.card (Point (I i) Bit))
    (hQ : ∀ i (p : OrderedPair (I i) Bit) w, (Q i).effect w ≠ 0 → even (block p.val.1 p.val.2) w)
    {K ζ : ℝ} (hK : 1 ≤ K) (hζ : 0 ≤ ζ)
    (hRaw : μ.average (repairRawAt ρ occ T B) ≤ 9 * ζ)
    (hPair : μ.average (pairAt ρ occ P Q) ≤ 6 * K * ζ)
    (hPoint : μ.average (pointAt ρ occ B P) ≤ 6 * K * ζ) :
    μ.average (repairErrorAt ρ occ B P) ≤ 450 * K * ζ := by
  have h := μ.mono (fun o =>
    occurrence_estimate ρ (occ o).2 (T o) (B (occ o).1) (P (occ o).1) (Q (occ o).1)
      hρ (hcard (occ o).1) (hQ (occ o).1))
  change μ.average (repairErrorAt ρ occ B P) ≤ μ.average (fun o =>
    3 * (pairAt ρ occ P Q o +
      3 * (repairRawAt ρ occ T B o + 4 * pointAt ρ occ B P o + 2 * pairAt ρ occ P Q o) +
      repairRawAt ρ occ T B o)) at h
  simp only [Average.scale, Average.add] at h
  have hζ' : ζ ≤ K * ζ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hζ]
  linarith only [h, hRaw, hPair, hPoint, hζ']

end Papers.LowTotalDegree.ProjectionPCPShortOccurrenceBudget
