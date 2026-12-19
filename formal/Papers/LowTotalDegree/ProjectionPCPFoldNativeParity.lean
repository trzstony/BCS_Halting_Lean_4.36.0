module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeBounds
public import Papers.LowTotalDegree.ProjectionPCPCompactBellScore
import Mathlib.Tactic

/-! The actual normalized signed wire is also a literal XOR distribution:
sample its absolute row weight and impose that row's sign. Its Born
acceptance is exactly the affine quantum score used by the reduction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeParity

open QuantumParallelRepetition BCSHalting.ThreePlayerXORNative Cslib.BitString
open ProjectionPCPFoldNativeValues ProjectionPCPFoldNativeBounds ProjectionPCPFoldNativeRealScore
open ProjectionPCPCompactBorn ProjectionPCPCompactBellScore

variable {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]

open Classical in
def success (w : NormalizedWire) (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (A : Question → Cslib.Quantum.POVM Bool d₁)
    (B : Question → Cslib.Quantum.POVM Bool d₂)
    (C : Question → Cslib.Quantum.POVM Bool d₃) : ℝ :=
  (w.1.map fun t =>
    let z := (t.2 : ℝ) / (w.2 : ℝ)
    |z| * acceptProb ρ (A t.1.1) (B t.1.2.1) (C t.1.2.2) (target z)).sum

private theorem linear_list {T : Type} (l : List T) (f g : T → ℝ) (q : ℝ) :
    (l.map fun t => (f t + g t) / q).sum = ((l.map f).sum + (l.map g).sum) / q := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

private theorem divided_list {T : Type} (l : List T) (f : T → ℝ) (q : ℝ) :
    (l.map fun t => f t / q).sum = (l.map f).sum / q := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, add_div]

open Classical in
theorem success_eq (w : NormalizedWire) (h : Normalized w)
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (A : Question → Cslib.Quantum.POVM Bool d₁)
    (B : Question → Cslib.Quantum.POVM Bool d₂)
    (C : Question → Cslib.Quantum.POVM Bool d₃) :
    success w ρ A B C = (1 + nativeRealScore w (pointCorrelation ρ A B C)) / 2 := by
  let z (t : SignedRow) : ℝ := (t.2 : ℝ) / (w.2 : ℝ)
  let corr := pointCorrelation ρ A B C
  have hnorm : (w.1.map fun t => |z t|).sum = 1 := by
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) h.2.2
    simpa only [z, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_abs,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one] using hcast
  have hlinear : (w.1.map fun t => z t * corr t.1).sum = nativeRealScore w corr := by
    unfold nativeRealScore
    rw [← divided_list]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    exact div_mul_eq_mul_div _ _ _
  unfold success
  have he : (w.1.map fun t =>
      |z t| * acceptProb ρ (A t.1.1) (B t.1.2.1) (C t.1.2.2) (target (z t))) =
      w.1.map (fun t => (|z t| + z t * corr t.1) / 2) := by
    apply List.map_congr_left
    intro t _
    rw [accept_eq_bias, ← mul_div_assoc, mul_add, mul_one, ← mul_assoc, abs_mul_target]
    rfl
  change (w.1.map fun t =>
    |z t| * acceptProb ρ (A t.1.1) (B t.1.2.1) (C t.1.2.2) (target (z t))).sum = _
  rw [he, linear_list, hnorm, hlinear]

open Classical in
theorem success_le_one (w : NormalizedWire) (h : Normalized w)
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (A : Question → Cslib.Quantum.POVM Bool d₁)
    (B : Question → Cslib.Quantum.POVM Bool d₂)
    (C : Question → Cslib.Quantum.POVM Bool d₃) :
    success w ρ A B C ≤ 1 := by
  have hNorm : (w.1.map fun t => |(t.2 : ℝ) / (w.2 : ℝ)|).sum = 1 := by
    have hCast := congrArg (fun x : ℚ => (x : ℝ)) h.2.2
    simpa only [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_abs,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one] using hCast
  rw [← hNorm]
  apply List.sum_le_sum
  intro t _
  exact mul_le_of_le_one_right (abs_nonneg _) (accept_le_one ρ _ _ _ _)

open Classical in
theorem nativeBias_bdd (w : NormalizedWire) (h : Normalized w) : BddAbove (nativeBiasSet w) := by
  refine ⟨1, ?_⟩
  rintro x ⟨a, b, c, fa, fb, fc, ρ, A, B, C, rfl⟩
  let _ := fa
  let _ := fb
  let _ := fc
  have hp := success_le_one w h ρ A B C
  rw [success_eq w h] at hp
  linarith

open Classical in
theorem nativeXor_le_one (w : NormalizedWire) (h : Normalized w) : nativeXorValue w ≤ 1 := by
  apply Real.sSup_le ?_ zero_le_one
  rintro y ⟨x, hx, rfl⟩
  have h' : x ≤ 1 := by
    have : (1 : ℝ) ∈ upperBounds (nativeBiasSet w) := by
      rintro _ ⟨a,b,c,fa,fb,fc,ρ,A,B,C,rfl⟩
      let _ := fa
      let _ := fb
      let _ := fc
      have hp := success_le_one w h ρ A B C
      rw [success_eq w h] at hp
      linarith
    exact this hx
  linarith

theorem nativeXor_ge_half (w : NormalizedWire) (h : Normalized w) :
    1 / 2 ≤ nativeXorValue w := by
  apply HasClassical.le_nativeXor _ (nativeBias_bdd w h)
  let score := nativeRealScore w (fun _ => 1)
  by_cases hp : 0 ≤ score
  · refine ⟨fun _ => false, fun _ => false, fun _ => false, ?_⟩
    have hs : signCorr (fun _ => false) (fun _ => false) (fun _ => false) = fun _ => 1 := by
      funext q
      simp [signCorr]
    rw [hs]
    change 1 / 2 ≤ (1 + score) / 2
    linarith
  · refine ⟨fun _ => true, fun _ => false, fun _ => false, ?_⟩
    have hs : signCorr (fun _ => true) (fun _ => false) (fun _ => false) = fun _ => -1 := by
      funext q
      simp [signCorr]
    rw [hs]
    have hn : nativeRealScore w (fun _ => -1) = -score := by
      simp only [score, nativeRealScore, List.sum_map_mul_right]
      ring
    rw [hn]
    linarith

theorem factor_two_every_normalized_wire (w : NormalizedWire) (h : Normalized w) :
    nativeXorValue w / 2 ≤ (1 / 2 : ℝ) ∧ 1 / 2 ≤ nativeXorValue w :=
  ⟨by linarith [nativeXor_le_one w h], nativeXor_ge_half w h⟩

end Papers.LowTotalDegree.ProjectionPCPFoldNativeParity
