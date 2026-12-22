module

public import Papers.LowTotalDegree.TupleIndividualAfterDiagonal
import Mathlib.Tactic

/-! The first diagonal branch of the actual individual-degree wire sampler.
Its direction is the full raw vector, and its canonical representative hides
the scalar point on the line. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix MvPolynomial Cslib.Quantum EndToEnd StrategyMatrix
open BCSHalting.RecoveryDistance (prob_map prob_nonneg)
open BCSHalting.RecoveryTripleDesign (uniformPOVM prob_uniformPOVM)
open scoped ComplexOrder

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty L] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "Diag" => (I → Fin (d + 1) → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The actual visible representative. When the direction vanishes, the
singleton line is identified by its unique point. -/
noncomputable def individualDiagRepresentative (j : Fin (m + 1)) (x raw : Pt) : Pt :=
  let v := suffixDirection j raw
  if hv : v = 0 then x else representativeLinear v (firstPivot v hv) x

/-- A wire answer evaluated at each ambient point, retaining the raw
direction. Only the first branch is passed to the uniform line test. -/
noncomputable def individualDiagonalWord (v : Pt) (c : Diag) : Word :=
  if hv : v = 0 then fun _ i => (polynomialFromWire (c i)).eval 0
  else fun x i => (polynomialFromWire (c i)).eval
    (x (firstPivot v hv) / v (firstPivot v hv))

theorem individualDiagonalWord_legal {s : Finset Pt} {v : Pt} (hv : v ∈ lineDirs s) (c : Diag) :
    Legal (tupleCode F I (m + 1) d) s (individualDiagonalWord v c) := by
  obtain ⟨hv', x, _, rfl⟩ := mem_filter.mp hv
  have hn : v ≠ 0 := ne_of_mem_erase hv'
  let j := firstPivot v hn
  let b := representativeLinear v j x
  have hj : v j ≠ 0 := firstPivot_nonzero v hn
  have hb : line b v = line x v := line_eq_of_mem (representative_in_line v x j)
  rw [← hb]
  apply (legal_tuple_iff_univariate hn _).mpr
  intro i
  refine ⟨polynomialFromWire (c i), polynomialFromWire_degree _, fun t => ?_⟩
  simp only [individualDiagonalWord, dite_eq_right hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (polynomialFromWire (c i)).eval ((b j + t * v j) / v j) = _
  rw [show b j = 0 from representative_zero_pivot hj x, zero_add, mul_div_cancel_right₀ _ hj]

/-- The actual first diagonal strategy passed to the geometric sampler, with
the independent extra label averaged before applying the uniform tuple test. -/
noncomputable def individualDiagonalPOVM
    (M : L → Fin (m + 1) → Pt → Pt → POVM Diag ι) (s : Finset Pt) (raw : Pt) : POVM Word ι :=
  uniformPOVM univ univ_nonempty
    (fun l => mapOutcome (individualDiagonalWord raw) (M l 0 raw (visibleLineAnchor s raw)))

theorem individualDiagonalPOVM_legal
    (M : L → Fin (m + 1) → Pt → Pt → POVM Diag ι)
    (s : Finset Pt) (v : Pt) (hv : v ∈ lineDirs s) (w : Word)
    (hw : ¬Legal (tupleCode F I (m + 1) d) s w) : (individualDiagonalPOVM M s v).effect w = 0 := by
  have he (l : L) :
      (mapOutcome (individualDiagonalWord v) (M l 0 v (visibleLineAnchor s v))).effect w = 0 := by
    apply mapOutcome_effect_zero
    intro a ha
    exact hw (ha ▸ individualDiagonalWord_legal hv a)
  simp only [individualDiagonalPOVM, uniformPOVM]
  rw [sum_eq_zero (fun l _ => he l), smul_zero]

/-- The original sampled diagonal comparison keeps the entire raw vector
visible and evaluates the wire at the checked point, including parameter
zero in the singleton convention. -/
noncomputable def individualDiagonalReject (ρ : Density)
    (M : L → Fin (m + 1) → Pt → Pt → POVM Diag ι) (B : Pt → POVM Sym κ) (j : Fin (m + 1)) : ℝ :=
  avg univ (fun l => avg univ (fun x : Pt => avg univ (fun raw : Pt =>
    MixedBlock.prob ρ (M l j raw (individualDiagRepresentative j x raw)) (B x)
      (fun a b => individualDiagonalWord (suffixDirection j raw) a x ≠ b))))

theorem individualDiagonal_labeled_loss {ρ : Density} (hρ : ρ.PosSemidef)
    (M : L → Fin (m + 1) → Pt → Pt → POVM Diag ι) (B : Pt → POVM Sym κ) :
    labeledLineLoss ρ (individualDiagonalPOVM M) B ≤ individualDiagonalReject ρ M B 0 := by
  classical
  unfold labeledLineLoss individualDiagonalReject
  rw [avg_swap (univ : Finset L) (univ : Finset Pt)]
  refine avg_mono univ fun x _ => ?_
  rw [avg_swap (univ : Finset L) (univ : Finset Pt)]
  refine avg_mono univ fun raw _ => ?_
  by_cases hraw : raw = 0
  · simp only [hraw, ite_true]
    exact avg_nonneg _ fun l _ => prob_nonneg hρ _ _ _
  · have hmem : raw ∈ lineDirs (line x raw) := by
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hraw, mem_univ _⟩, x, mem_line_base x raw, rfl⟩
    have hAnchor := visibleLineAnchor_eq hmem (mem_line_base x raw)
    have hDir : suffixDirection (0 : Fin (m + 1)) raw = raw :=
      suffixDirection_first (Nat.succ_pos _) raw
    have hRep : individualDiagRepresentative 0 x raw = visibleLineAnchor (line x raw) raw := by
      simp [individualDiagRepresentative, hDir, hAnchor, hraw]
    simp only [hraw, ite_false, individualDiagonalPOVM, prob_uniformPOVM, hDir, hRep]
    rw [avg, div_eq_mul_inv, mul_comm _ ((univ : Finset L).card : ℝ)⁻¹]
    refine le_of_eq (congrArg (((univ : Finset L).card : ℝ)⁻¹ * ·) (sum_congr rfl fun l _ => ?_))
    have hmap := prob_map hρ (M l 0 raw (visibleLineAnchor (line x raw) raw)) (B x)
      (individualDiagonalWord raw) id (fun w b => w x ≠ b)
    rwa [mapOutcome_id] at hmap

end Papers.LowTotalDegree.Tuple
