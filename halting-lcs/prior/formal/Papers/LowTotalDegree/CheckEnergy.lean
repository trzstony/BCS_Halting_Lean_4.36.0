module

public import Papers.LowTotalDegree.Subspace
public import Papers.LowTotalDegree.Closing
import Mathlib.Tactic

/-!
# Energy of compression after a check

Section 4 of the revised label-free note. The operator list is kept in the ambient matrix
space so that commutators use the original involutions.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (S : Setup d ι)

omit [DecidableEq ι] in
/-- Ambient compression by P adds at most two square roots of the cut energy. -/
theorem sqrt_energy_sandwich_le {κ : Type*} [Fintype κ] {P : Matrix d d ℂ}
    (hp : Adm (fun _ : Unit => P)) {K : κ → Matrix d d ℂ} (hK : Adm K) :
    √(S.energy (fun a => P * (K a * P))) ≤
      √(S.energy K) + 2 * √(S.energy (fun _ : Unit => P)) := by
  classical
  let U : Unit → Matrix d d ℂ := fun _ => P
  let K' : κ × Unit → Matrix d d ℂ := fun a => K a.1 * P
  have hK' : Adm K' := Adm.prod (K := K) (W := U) hK hp
  have h₁ := S.sqrt_energy_prod_le (K := K) (W := U) hK hp
  have h₂ := S.sqrt_energy_prod_le (K := U) (W := K') hp hK'
  have he₁ : S.energy K' = S.energy (fun a => K a * P) := S.energy_unit_right K'
  have he₂ : S.energy (fun p : Unit × (κ × Unit) => U p.1 * K' p.2) =
      S.energy (fun a => P * (K a * P)) := by
    calc
      _ = S.energy (fun a : κ × Unit => P * (K a.1 * P)) :=
        S.energy_unit_left (fun p : Unit × (κ × Unit) => U p.1 * K' p.2)
      _ = _ := S.energy_unit_right (fun a : κ × Unit => P * (K a.1 * P))
  change √(S.energy K') ≤ √(S.energy K) + √(S.energy U) at h₁
  rw [he₂, he₁] at h₂
  rw [he₁] at h₁
  change √(S.energy (fun a => P * (K a * P))) ≤ √(S.energy K) + 2 * √(S.energy U)
  linarith only [h₁, h₂]

omit [DecidableEq ι] in
/-- Ambient energy after checking and compressing, before rescaling to the trace on the cut. -/
theorem sqrt_energy_compressed_check_le [Nonempty d] {A ε ζ : ℝ} (hA : 0 < A)
    (hR : S.Rob A ε ζ)
    {κ : Type*} [Fintype κ] {K : κ → Matrix d d ℂ} (hK : Adm K)
    {P : Matrix d d ℂ} (hP : Adm (fun _ : Unit => P)) :
    √(S.energy (fun a => P * (S.CW K a * P))) ≤
      √((1 - 1 / A) * S.energy K + ζ / A +
        √(lhs K / Fintype.card d) * √(ε / 2)) + 2 * √(S.energy (fun _ : Unit => P)) := by
  classical
  exact (S.sqrt_energy_sandwich_le hP (S.adm_CW hK)).trans
    (add_le_add_left (Real.sqrt_le_sqrt (S.energy_CW_le hR hA hK)) _)

omit [DecidableEq ι] in
/-- The paper's energy recurrence after normalizing by the cut mass. The mass bound is
the statement that the input list has normalized mass at most one on the cut. -/
theorem energy_compressed_check_le [Nonempty d] {A ε ζ p : ℝ} (hA : 1 ≤ A)
    (hζ : 0 ≤ ζ) (hp : 0 < p) (hp1 : p ≤ 1) (hR : S.Rob A ε ζ)
    {κ : Type*} [Fintype κ] {K : κ → Matrix d d ℂ} (hK : Adm K)
    (hMass : lhs K / Fintype.card d ≤ p) {P : Matrix d d ℂ}
    (hP : Adm (fun _ : Unit => P)) :
    let η := (S.energy (fun _ : Unit => P) + √ε + ζ) / p
    S.energy (fun a => P * (S.CW K a * P)) / p ≤
      (1 - 1 / (2 * A)) * (S.energy K / p) + 18 * A * η := by
  classical
  let E := S.energy (fun _ : Unit => P)
  let β := E / p
  let η := (E + √ε + ζ) / p
  change S.energy (fun a => P * (S.CW K a * P)) / p ≤ _
  have hE : 0 ≤ E := S.energy_nonneg _
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hβ : β ≤ η := by
    apply div_le_div_of_nonneg_right _ hp.le
    linarith [Real.sqrt_nonneg ε]
  have hC := S.energy_CW_le hR (by linarith : 0 < A) hK
  have hComm : (√(lhs K / Fintype.card d) * √(ε / 2)) / p ≤ √(ε / (2 * p)) := by
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg (ε / 2))
    apply (div_le_div_of_nonneg_right h hp.le).trans
    have hs : 0 < √p := Real.sqrt_pos.2 hp
    rw [← div_div, Real.sqrt_div' _ hp.le]
    field_simp
    rw [Real.sq_sqrt hp.le, mul_comm]
  have hCheck : S.energy (S.CW K) / p ≤ (1 - 1 / A) * (S.energy K / p) + η := by
    have hC' := div_le_div_of_nonneg_right hC hp.le
    rw [add_div, add_div, mul_div_assoc, div_div] at hC'
    have hη' := check_error_le hA hp hp1 hζ hE (ε := ε)
    linarith only [hC', hη', hComm]
  have hSand := S.sqrt_energy_sandwich_le hP (S.adm_CW hK)
  have hSand' : √(S.energy (fun a => P * (S.CW K a * P)) / p) ≤
      √(S.energy (S.CW K) / p) + 2 * √β := by
    unfold β
    simp only [Real.sqrt_div' _ hp.le]
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hSand (Real.sqrt_nonneg _)
  have hKenergy : 0 ≤ S.energy K / p := div_nonneg (S.energy_nonneg _) hp.le
  exact energy_convex hA (div_nonneg (S.energy_nonneg _) hp.le) hKenergy hη
    (energy_sqrt_step hA hKenergy hη hβ hCheck hSand')

end Papers.LowTotalDegree.Joint.Setup
