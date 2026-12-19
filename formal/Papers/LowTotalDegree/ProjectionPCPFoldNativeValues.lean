module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeRealScore
public import Papers.LowTotalDegree.ProjectionPCPCompactBell
import Mathlib.Tactic

/-! Interpret the native signed rows with actual separated, finite
quantum strategies. Independent injective names preserve strategy spaces
in both directions; unused questions can be assigned a constant POVM. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeValues

open Matrix Finset QuantumParallelRepetition BCSHalting.ThreePlayerXORNative
open BCSHalting.ThreePlayerXORFolded ProjectionPCPFoldNativeRealScore Cslib.BitString
open BCSHalting.ThreePlayerXORReduction
open ProjectionPCPCompactXOR ProjectionPCPCompactBell
open scoped Kronecker

open Classical in
def pointCorrelation {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : Question → Cslib.Quantum.POVM Bool d₁)
    (MB : Question → Cslib.Quantum.POVM Bool d₂)
    (MC : Question → Cslib.Quantum.POVM Bool d₃) (q : Questions) : ℝ :=
  BCSHalting.ComparisonOperatorCauchy.expect ρ
    (((MA q.1).observable ⊗ₖ (MB q.2.1).observable) ⊗ₖ (MC q.2.2).observable)

open Classical in
def nativeBiasSet (w : NormalizedWire) : Set ℝ := {x |
  ∃ (d₁ d₂ d₃ : Type) (f₁ : Fintype d₁) (f₂ : Fintype d₂) (f₃ : Fintype d₃),
    letI := f₁
    letI := f₂
    letI := f₃
    ∃ (ρ : DensityMatrix ((d₁ × d₂) × d₃))
      (MA : Question → Cslib.Quantum.POVM Bool d₁)
      (MB : Question → Cslib.Quantum.POVM Bool d₂)
      (MC : Question → Cslib.Quantum.POVM Bool d₃),
      nativeRealScore w (pointCorrelation ρ MA MB MC) = x}

def nativeBellValue (w : NormalizedWire) : ℝ := sSup (abs '' nativeBiasSet w)
def nativeXorValue (w : NormalizedWire) : ℝ :=
  sSup ((fun y : ℝ => (1 + y) / 2) '' nativeBiasSet w)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  (w : NormalizedWire) (G : Game X Y A B) (P : X → Y → A → B) (a₀ : A) (b₀ : B) (r : ℝ)

structure ExactLocalScore where
  left : (X × Rep a₀) ↪ Question
  middle : (Y × Rep b₀) ↪ Question
  right : (X × Rep a₀) ↪ Question
  score : ∀ c : Questions → ℝ, nativeRealScore w c =
    ∑ q : Displayed (X × Y) a₀ b₀, coefficient G P a₀ b₀ r q *
      c (left (q.1.1,q.2.1), middle (q.1.2,q.2.2.1), right (q.1.1,q.2.2.2))

variable {w G P a₀ b₀ r}

open Classical in
theorem ExactLocalScore.raw_eq (H : ExactLocalScore w G P a₀ b₀ r)
    {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (MA : Question → Cslib.Quantum.POVM Bool d₁)
    (MB : Question → Cslib.Quantum.POVM Bool d₂)
    (MC : Question → Cslib.Quantum.POVM Bool d₃) :
    nativeRealScore w (pointCorrelation ρ MA MB MC) = rawBias G P a₀ b₀ r ρ
      (fun x f => MA (H.left (x,f))) (fun y g => MB (H.middle (y,g)))
      (fun x h => MC (H.right (x,h))) := by
  rw [H.score]
  rfl

private def extend {Q T U : Type} (e : Q ↪ T) (m : Q → U) (u₀ : U) (t : T) : U := by
  classical
  exact if h : ∃ q, e q = t then m h.choose else u₀

private theorem extend_key {Q T U : Type} (e : Q ↪ T) (m : Q → U) (u₀ : U) (q : Q) :
    extend e m u₀ (e q) = m q := by
  classical
  unfold extend
  have h : ∃ u, e u = e q := ⟨q, rfl⟩
  rw [dite_eq_left h, e.injective h.choose_spec]

open Classical in
private def fallback (d : Type) [Fintype d] : Cslib.Quantum.POVM Bool d :=
  Cslib.Quantum.POVM.const false

open Classical in
theorem ExactLocalScore.biasSet_eq (H : ExactLocalScore w G P a₀ b₀ r) :
    nativeBiasSet w = biasSet G P a₀ b₀ r := by
  ext z
  constructor
  · rintro ⟨d₁,d₂,d₃,f₁,f₂,f₃,ρ,A,B,C,h⟩
    let _ := f₁
    let _ := f₂
    let _ := f₃
    exact ⟨d₁, d₂, d₃, f₁, f₂, f₃, ρ,
      (fun x f => A (H.left (x, f))), (fun y g => B (H.middle (y, g))),
      (fun x u => C (H.right (x, u))), (H.raw_eq ρ A B C).symm.trans h⟩
  · rintro ⟨d₁,d₂,d₃,f₁,f₂,f₃,ρ,A,B,C,h⟩
    let _ := f₁
    let _ := f₂
    let _ := f₃
    let A' := extend H.left (fun q => A q.1 q.2) (fallback d₁)
    let B' := extend H.middle (fun q => B q.1 q.2) (fallback d₂)
    let C' := extend H.right (fun q => C q.1 q.2) (fallback d₃)
    refine ⟨d₁,d₂,d₃,f₁,f₂,f₃,ρ,A',B',C',?_⟩
    simpa only [H.raw_eq, A', B', C', extend_key] using h

theorem ExactLocalScore.values (H : ExactLocalScore w G P a₀ b₀ r) :
    nativeBellValue w = bellValue G P a₀ b₀ r ∧
      nativeXorValue w = xorValue G P a₀ b₀ r := by
  simp only [nativeBellValue, nativeXorValue, H.biasSet_eq, bellValue, xorValue, and_self]

def signCorr (a b c : Question → Bool) (q : Questions) : ℝ :=
  signVal (a q.1) * signVal (b q.2.1) * signVal (c q.2.2)

def HasClassical (w : NormalizedWire) (p : ℝ) : Prop :=
  ∃ a b c : Question → Bool, p ≤ (1 + nativeRealScore w (signCorr a b c)) / 2

open Classical in
private theorem const_observable {d : Type} [Fintype d] (u : Bool) :
    (@Cslib.Quantum.POVM.const d Bool _ _ (Classical.decEq d)
      (inferInstance : DecidableEq Bool) u).observable = signVal u • (1 : Matrix d d ℂ) := by
  cases u <;> simp [Cslib.Quantum.POVM.observable, Cslib.Quantum.POVM.const]

private theorem expect_smul_identity {d : Type} [Fintype d] [DecidableEq d]
    (ρ : DensityMatrix d) (u : ℝ) :
    BCSHalting.ComparisonOperatorCauchy.expect ρ (u • (1 : Matrix d d ℂ)) = u := by
  simp only [BCSHalting.ComparisonOperatorCauchy.expect, Matrix.mul_smul,
    Matrix.trace_smul, ρ.trace_one, Complex.real_smul, mul_one, Complex.ofReal_re]

open Classical in
theorem point_same (a b c : Question → Bool) (q : Questions) :
    pointCorrelation pointState (fun x => deterministicPOVM (a x))
      (fun y => deterministicPOVM (b y)) (fun z => deterministicPOVM (c z)) q =
        signCorr a b c q := by
  simp only [pointCorrelation, deterministicPOVM, const_observable, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, signCorr, expect_smul_identity]
  ring

open Classical in
theorem HasClassical.le_nativeXor {p : ℝ} (h : HasClassical w p)
    (hb : BddAbove (nativeBiasSet w)) : p ≤ nativeXorValue w := by
  obtain ⟨a, b, c, hc⟩ := h
  have hm : nativeRealScore w (signCorr a b c) ∈ nativeBiasSet w := by
    refine ⟨Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, pointState,
      (fun x => deterministicPOVM (a x)), (fun x => deterministicPOVM (b x)),
      (fun x => deterministicPOVM (c x)), ?_⟩
    apply congrArg (nativeRealScore w)
    funext q
    exact point_same a b c q
  have hmono : Monotone (fun x : ℝ => (1 + x) / 2) := fun _ _ hxy => by linarith
  exact hc.trans (le_csSup (hmono.map_bddAbove hb) ⟨_, hm, rfl⟩)

theorem ExactLocalScore.classical (H : ExactLocalScore w G P a₀ b₀ r) (p ε : ℝ)
    (hr : r = 1 - 2 * p) (h : GoodClassical G P a₀ b₀ p ε) :
    HasClassical w (1 - ε) := by
  obtain ⟨a, b, h⟩ := h
  let a' := extend H.left (fun q => q.2.val (a q.1)) false
  let b' := extend H.middle (fun q => q.2.val (b q.1)) false
  let c' := extend H.right (fun q => q.2.val (a q.1)) false
  refine ⟨a', b', c', ?_⟩
  rw [H.score]
  simpa only [hr, localCoordinateCorr, signCorr, a', b', c', extend_key] using h

end Papers.LowTotalDegree.ProjectionPCPFoldNativeValues
