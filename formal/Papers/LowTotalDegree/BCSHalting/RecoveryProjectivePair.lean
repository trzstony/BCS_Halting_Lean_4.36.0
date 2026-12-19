module

public import Papers.LowTotalDegree.BCSHalting.RecoveryMaskMarginals
public import Papers.LowTotalDegree.BCSHalting.RecoveryReadout
import Mathlib.Tactic

/-! Comparison with decoded affine answers on a fixed supported question pair.
The variable masks are independent and the four decoder POVMs are fixed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryProjectivePair

open Matrix Finset Cslib.Quantum StrategyMatrix
open RecoveryComparison RecoveryDistance RecoveryMaskMarginals RecoveryReadout
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

variable {F I J ι κ A B C : Type}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype C]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Mask" => Masks F I J

/-- The five-link endpoint experiment, with Alice decoding x and Bob decoding y. -/
noncomputable def endpoint (ρ : Density) (Ax : POVM A ι) (Dy : POVM B κ)
    (f : A → LeftCoeffs F I) (g : B → RightCoeffs F J) (L : Matrix J I F) (c : J → F)
    (m : Mask) : ℝ :=
  disagree ρ Ax Dy
    (fun a => traceBit m.1.val (m.2.2.1 ⬝ᵥ c) ^^
      (left_trace m.1.val m.2.2.2 m.2.1 (f a) ^^
        left_trace m.1.val (m.2.2.2 + Lᵀ *ᵥ m.2.2.1) (m.2.1 + 1) (f a)))
    (fun b => right_trace m.1.val m.2.2.1 (g b))

private theorem uniform_mono {T : Type} [Fintype T] {f g : T → ℝ} (h : ∀ t, f t ≤ g t) :
    (𝔼 t, f t) ≤ 𝔼 t, g t := by
  rw [← avg_eq_expect, ← avg_eq_expect]
  exact avg_mono uWeight_nonneg h

/-- The whole endpoint comparison lower-bounds half the recovered field loss. -/
theorem field_loss_le {ρ : Density} (hρ : ρ.PosSemidef) (Ax : POVM A ι) (Dy : POVM B κ)
    (f : A → LeftCoeffs F I) (g : B → RightCoeffs F J) (L : Matrix J I F) (c : J → F) :
    prob ρ Ax Dy (fun a b => (g b).1 ≠ L *ᵥ (f a).1 + c) ≤
      2 * (𝔼 m : Mask, endpoint ρ Ax Dy f g L c m) := by
  let loss := prob ρ Ax Dy (fun a b => (g b).1 ≠ L *ᵥ (f a).1 + c)
  let : Nonempty (TraceIndex F) := ⟨⟨1, one_ne_zero⟩⟩
  have h (r : TraceIndex F) (t : F) (h : I → F) :
      loss ≤ 2 * (𝔼 s : J → F, endpoint ρ Ax Dy f g L c (r, t, s, h)) := by
    simpa only [loss, endpoint, expect_eq_inv_sum, div_eq_mul_inv,
      mul_comm (Fintype.card (J → F) : ℝ)⁻¹] using
      (reject_field_le_trace hρ Ax Dy f g L c r.val r.property h t)
  calc
    _ = 𝔼 (_r : TraceIndex F), 𝔼 (_t : F), 𝔼 (_h : I → F), loss := by
      simp only [Fintype.expect_const, loss]
    _ ≤ 𝔼 r : TraceIndex F, 𝔼 t : F, 𝔼 h : I → F,
        2 * (𝔼 s : J → F, endpoint ρ Ax Dy f g L c (r, t, s, h)) :=
      uniform_mono fun r => uniform_mono fun t => uniform_mono fun h' => h r t h'
    _ = _ := by
      simp only [Finset.mul_expect, joint_expect]
      refine congrArg (Finset.expect univ) (funext fun r => ?_)
      refine congrArg (Finset.expect univ) (funext fun t => ?_)
      exact expect_comm (fun h s => 2 * endpoint ρ Ax Dy f g L c (r, t, s, h))

/-- Concrete mask law and all four fixed-space decoders. The measurement at
each comparison equation is common to the three row readouts. -/
theorem field_comparison {ρ : Density} (hρ : ρ.PosSemidef)
    (Ax : POVM A ι) (Dx : POVM A κ) (Ay : POVM B ι) (Dy : POVM B κ)
    (f : A → LeftCoeffs F I) (g : B → RightCoeffs F J) (L : Matrix J I F) (c : J → F)
    (origX : (I → F) → F → TraceIndex F → POVM Bool κ)
    (origY : (J → F) → TraceIndex F → POVM Bool κ)
    (row : Mask → POVM C ι) (z₀ z₁ z₂ : Mask → C → Bool)
    (hLegal : ∀ m a,
      z₂ m a = (traceBit m.1.val (m.2.2.1 ⬝ᵥ c) ^^ (z₀ m a ^^ z₁ m a)))
    {errX errY : ℝ}
    (hx : prob ρ Ax Dx (· ≠ ·) ≤ errX) (hy : prob ρ Ay Dy (· ≠ ·) ≤ errY)
    (hxPred : (𝔼 r : TraceIndex F, 𝔼 t : F, 𝔼 h : I → F,
      disagree ρ Ax (origX h t r) (fun a => left_trace r.val h t (f a)) id) ≤ errX)
    (hyPred : (𝔼 r : TraceIndex F, 𝔼 s : J → F,
      disagree ρ Ay (origY s r) (fun a => right_trace r.val s (g a)) id) ≤ errY) :
    prob ρ Ax Dy (fun a b => (g b).1 ≠ L *ᵥ (f a).1 + c) ≤
      10 * (13 * errX + 2 * errY +
        3 * ((𝔼 m : Mask, disagree ρ (row m) (origX m.2.2.2 m.2.1 m.1) (z₀ m) id) +
          (𝔼 m : Mask, disagree ρ (row m) (origX (m.2.2.2 + Lᵀ *ᵥ m.2.2.1) (m.2.1 + 1) m.1)
            (z₁ m) id) +
          (𝔼 m : Mask, disagree ρ (row m) (origY m.2.2.1 m.1) (z₂ m) id))) := by
  let : Nonempty (TraceIndex F) := ⟨⟨1, one_ne_zero⟩⟩
  let Z₀ (m : Mask) := origX m.2.2.2 m.2.1 m.1
  let Z₁ (m : Mask) := origX (m.2.2.2 + Lᵀ *ᵥ m.2.2.1) (m.2.1 + 1) m.1
  let Z₂ (m : Mask) := origY m.2.2.1 m.1
  let f₀ (m : Mask) (a : A) := left_trace m.1.val m.2.2.2 m.2.1 (f a)
  let f₁ (m : Mask) (a : A) :=
    left_trace m.1.val (m.2.2.2 + Lᵀ *ᵥ m.2.2.1) (m.2.1 + 1) (f a)
  let g₂ (m : Mask) (a : B) := right_trace m.1.val m.2.2.1 (g a)
  have hx₀ : avg uWeight (fun m => disagree ρ Ax (Z₀ m) (f₀ m) id) ≤ errX := by
    rw [avg_eq_expect, left₀ (fun h t r =>
      disagree ρ Ax (origX h t r) (fun a => left_trace r.val h t (f a)) id)]
    exact hxPred
  have hx₁ : avg uWeight (fun m => disagree ρ Ax (Z₁ m) (f₁ m) id) ≤ errX := by
    rw [avg_eq_expect, left₁ L (fun h t r =>
      disagree ρ Ax (origX h t r) (fun a => left_trace r.val h t (f a)) id)]
    exact hxPred
  have hy₂ : avg uWeight (fun m => disagree ρ Ay (Z₂ m) (g₂ m) id) ≤ errY := by
    rw [avg_eq_expect, right (fun s r =>
      disagree ρ Ay (origY s r) (fun a => right_trace r.val s (g a)) id)]
    exact hyPred
  have he := comparison_averaged hρ uWeight_nonneg uWeight_normalized Ax Dx Ay Dy row Z₀ Z₁ Z₂
    f₀ f₁ g₂ z₀ z₁ z₂ (fun m => traceBit m.1.val (m.2.2.1 ⬝ᵥ c)) hLegal
    hx hy hx₀ hx₁ hy₂
  simp only [avg_eq_expect] at he
  change (𝔼 m, endpoint ρ Ax Dy f g L c m) ≤ _ at he
  have hf := field_loss_le hρ Ax Dy f g L c
  linarith only [he, hf]

end Papers.LowTotalDegree.BCSHalting.RecoveryProjectivePair
