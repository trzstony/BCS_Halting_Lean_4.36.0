module

public import Papers.LowTotalDegree.BCSHalting.CornerSignIdentities
import Mathlib.Tactic

/-! The local normalized covariance bound gives the exact covariance
identity in the selected unitary quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerSelectedCovariance

open Filter Matrix CornerSignIdentities CornerProjectedBudget CornerBasisTransfer
open CornerWordTransport UniformWordProjections SlofstraSixRows TracialUnitaryQuotient
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

variable {N : ℕ → ℕ}
abbrev CMat (N : ℕ → ℕ) (i : ℕ) := Matrix (Fin (N i)) (Fin (N i)) ℂ

set_option maxHeartbeats 400000 in
-- Use the exact rank normalizer for this single supported corner.
theorem normalized_covariance {i : ℕ} (Q : CMat N i) (B : CornerCoordinates Q)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (ht : 0 < Q.trace.re) (hN : 0 < N i)
    (u s t : unitary (CMat N i)) (V : CornerUnitary Q)
    (hs : Commute (s : CMat N i) Q) (ht' : Commute (t : CMat N i) Q) :
    hsDistance
      (cornerUnitary B V * cornerUnitary B (CornerSignIdentities.restrict Q hQ hQQ s hs))
      (cornerUnitary B (CornerSignIdentities.restrict Q hQ hQQ t ht') * cornerUnitary B V) ≤
      2 * (‖(u : CMat N i) * Q - V.val‖ / Real.sqrt Q.trace.re) +
        ‖((u : CMat N i) * (s : CMat N i) - (t : CMat N i) * (u : CMat N i)) * Q‖ /
          Real.sqrt Q.trace.re := by
  let S₀ := CornerSignIdentities.restrict Q hQ hQQ s hs
  let T₀ := CornerSignIdentities.restrict Q hQ hQQ t ht'
  change hsDistance (cornerUnitary B V * cornerUnitary B S₀)
    (cornerUnitary B T₀ * cornerUnitary B V) ≤ _
  rw [← unitary_product B V S₀, ← unitary_product B T₀ V,
    hsDistance_corners B ht hN (product V S₀) (product T₀ V)]
  have hb := div_le_div_of_nonneg_right (covariance_local Q hQ hQQ u s t V hs ht')
    (Real.sqrt_nonneg Q.trace.re)
  rw [add_div, mul_div_assoc] at hb
  exact hb

variable {Y : ℕ → Type} [∀ i, Fintype (Y i)] {R : Type} [Fintype R]
variable (l : Filter ℕ) (Q : (i : ℕ) → Y i → CMat N i) (y : (i : ℕ) → Y i)
variable (hQ : ∀ i, Partition (Q i)) (B : ∀ i, CornerCoordinates (Q i (y i)))

omit [Fintype R] in
theorem restricted_mul (u v : Seqs N)
    (hu : ∀ i, Commute (u i : CMat N i) (Q i (y i)))
    (hv : ∀ i, Commute (v i : CMat N i) (Q i (y i))) :
    restricted Q y hQ B (u * v) (fun i => (hu i).mul_left (hv i)) =
      restricted Q y hQ B u hu * restricted Q y hQ B v hv := by
  funext i
  let q₀ := Q i (y i)
  let h₀ := ((hQ i).pos (y i)).isHermitian
  let idem := (hQ i).idem (y i)
  let a := CornerSignIdentities.restrict q₀ h₀ idem (u i) (hu i)
  let b := CornerSignIdentities.restrict q₀ h₀ idem (v i) (hv i)
  change cornerUnitary (B i) (CornerSignIdentities.restrict q₀ h₀ idem
    (u i * v i) ((hu i).mul_left (hv i))) = cornerUnitary (B i) a * cornerUnitary (B i) b
  rw [← unitary_product]
  congr 1
  have h_ext (x z : CornerUnitary q₀) (e : x.val = z.val) : x = z := by
    cases x
    cases z
    cases e
    rfl
  apply h_ext
  change ((u i : CMat N i) * (v i : CMat N i)) * q₀ =
    ((u i : CMat N i) * q₀) * ((v i : CMat N i) * q₀)
  change q₀ * q₀ = q₀ at idem
  have comm : (v i : CMat N i) * q₀ = q₀ * (v i : CMat N i) := (hv i).eq
  calc
    _ = ((u i : CMat N i) * (v i : CMat N i)) * (q₀ * q₀) :=
      congrArg _ idem.symm
    _ = ((u i : CMat N i) * ((v i : CMat N i) * q₀)) * q₀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (u i : CMat N i) (v i : CMat N i)]
    _ = ((u i : CMat N i) * (q₀ * (v i : CMat N i))) * q₀ := by rw [comm]
    _ = _ := by simp only [Matrix.mul_assoc]

omit [Fintype R] in
theorem restricted_one :
    restricted Q y hQ B 1 (fun i => Commute.one_left (Q i (y i))) = 1 := by
  funext i
  let q₀ := Q i (y i)
  let h₀ := ((hQ i).pos (y i)).isHermitian
  let idem := (hQ i).idem (y i)
  change cornerUnitary (B i) (CornerSignIdentities.restrict q₀ h₀ idem
    1 (Commute.one_left q₀)) = 1
  rw [← unitary_identity (B i) h₀ idem]
  congr 1
  have h_ext (x z : CornerUnitary q₀) (e : x.val = z.val) : x = z := by
    cases x
    cases z
    cases e
    rfl
  apply h_ext
  exact one_mul q₀

theorem covariance_tendsto [∀ i, Nonempty (Fin (N i))]
    (hn : ∀ i, Q i (y i) ≠ 0)
    (U S T : R → Seqs N) (V : ∀ i, R → CornerUnitary (Q i (y i)))
    (hS : ∀ r i, Commute (S r i : CMat N i) (Q i (y i)))
    (hT : ∀ r i, Commute (T r i : CMat N i) (Q i (y i)))
    (ε : ℕ → ℝ) (hε : Tendsto ε l (𝓝 0))
    (hV : ∀ i r, ‖(U r i : CMat N i) * Q i (y i) - (V i r).val‖ /
      Real.sqrt (Q i (y i)).trace.re ≤ ε i)
    (hc : Tendsto (fun i => cost Q (covarianceResidual U S T) i (y i)) l (𝓝 0))
    (r : R) :
    Tendsto (fun i => hsDistance
      (cornerUnitary (B i) (V i r) * restricted Q y hQ B (S r) (hS r) i)
      (restricted Q y hQ B (T r) (hT r) i * cornerUnitary (B i) (V i r))) l (𝓝 0) := by
  have ht (i : ℕ) : 0 < (Q i (y i)).trace.re := trace_pos Q i (y i) (hQ i) (hn i)
  have hN (i : ℕ) : 0 < N i := Fin.pos_iff_nonempty.2 inferInstance
  have hproj := projected_norm_tendsto l Q (covarianceResidual U S T) y ht hc r
  have hbig := (hε.const_mul (2 : ℝ)).add hproj
  simp only [mul_zero, zero_add] at hbig
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbig
    (fun _ => distance_nonneg _ _)
  intro i
  have hh := normalized_covariance (Q i (y i)) (B i)
    ((hQ i).pos (y i)).isHermitian ((hQ i).idem (y i)) (ht i) (hN i)
    (U r i) (S r i) (T r i) (V i r) (hS r i) (hT r i)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hV i r) (by norm_num)) le_rfl)

theorem quotient_covariance {d : ℕ → ℕ} (v s t : Seqs d)
    (h : Tendsto (fun i => hsDistance ((v * s) i) ((t * v) i)) l (𝓝 0)) :
    q l d v * q l d s * (q l d v)⁻¹ = q l d t := by
  have he := (q_eq_iff l d _ _).2 h
  rw [map_mul, map_mul] at he
  rw [he, mul_assoc, mul_inv_cancel, mul_one]

theorem covariance_selected [∀ i, Nonempty (Fin (N i))]
    (hn : ∀ i, Q i (y i) ≠ 0)
    (U S T : R → Seqs N) (V : ∀ i, R → CornerUnitary (Q i (y i)))
    (hS : ∀ r i, Commute (S r i : CMat N i) (Q i (y i)))
    (hT : ∀ r i, Commute (T r i : CMat N i) (Q i (y i)))
    (ε : ℕ → ℝ) (hε : Tendsto ε l (𝓝 0))
    (hV : ∀ i r, ‖(U r i : CMat N i) * Q i (y i) - (V i r).val‖ /
      Real.sqrt (Q i (y i)).trace.re ≤ ε i)
    (hc : Tendsto (fun i => cost Q (covarianceResidual U S T) i (y i)) l (𝓝 0))
    (r : R) :
    let d : ℕ → ℕ := fun i => rank (B i)
    let v : GroupQuotient l d := q l d (fun i => cornerUnitary (B i) (V i r))
    let s : GroupQuotient l d := q l d (restricted Q y hQ B (S r) (hS r))
    let t : GroupQuotient l d := q l d (restricted Q y hQ B (T r) (hT r))
    v * s * v⁻¹ = t :=
  quotient_covariance l _ _ _ (covariance_tendsto l Q y hQ B hn U S T V hS hT ε hε hV hc r)

end Papers.LowTotalDegree.BCSHalting.CornerSelectedCovariance
