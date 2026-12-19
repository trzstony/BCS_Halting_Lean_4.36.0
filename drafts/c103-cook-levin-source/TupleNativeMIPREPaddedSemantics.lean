module

public import Papers.LowTotalDegree.TupleNativeMIPREPaddedSource
public import Papers.LowTotalDegree.TupleNativeMIPREClauseFormat
import Mathlib.Tactic

/-! Instantiate the exact answer-array hypothesis with the original padded
Cook–Levin describer. The first two arrays encode the two bounded answer
strings separately, using the original zero/one/blank tape encoding. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRE MIPRE.Cost MIPRE.SAT
open MIPRE.TM.CookLevin MIPRE.TM.CookLevin.Pad MIPRE.TM.CookLevin.Desc

variable {X Y : Type} {k : ℕ}

def nativeMIPREPaddedAccept (D : Decider) (n T : ℕ)
    (left : BinaryWord (Fin k) → X × ℕ) (right : BinaryWord (Fin k) → Y × ℕ)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (u : BinaryWord (Fin k)) (a b : SourceAnswer T) : Prop :=
  D.AcceptsWithin n (nativeBoolPacket (el (left u).1)) (nativeBoolPacket (er (right u).1))
    a.val b.val T

set_option maxRecDepth 6000 in
theorem nativeMIPREPaddedCircuitSpec (D : Decider) (n T Q σ : ℕ)
    (left : BinaryWord (Fin k) → X × ℕ) (right : BinaryWord (Fin k) → Y × ℕ)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (hV : ∀ u, Valid D.prog n T Q σ (nativeBoolPacket (el (left u).1))
      (nativeBoolPacket (er (right u).1))) :
    NativeSourceCircuitSpec (nativeMIPREPaddedWidths T σ)
      (fun u => mipreRawGates (Pad.describe ((D.prog, n, T, Q, σ),
        nativeBoolPacket (el (left u).1), nativeBoolPacket (er (right u).1))))
      (nativeMIPREPaddedAccept D n T left right el er) := by
  constructor
  intro u b₀ b₁
  let W := innerDim T σ
  let x := nativeBoolPacket (el (left u).1)
  let y := nativeBoolPacket (er (right u).1)
  let C := Pad.describe ((D.prog, n, T, Q, σ), x, y)
  have hsource : C.DescribesDecider W W D n x y T :=
    Pad.describe_describes D n T Q σ x y (hV u)
  constructor
  · rintro ⟨v, hv₀, hv₁, hv⟩
    have hsat := (nativeMIPREFormula_sat C W v).mpr hv
    rw [hv₀, hv₁] at hsat
    obtain ⟨a, b, ha, hb, h₀, h₁, hacc⟩ :=
      (hsource b₀ b₁).mp ⟨v 2, v 3, v 4, hsat⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun i => (h₀ i).trans (nativeMIPRETapeBit_eq a i),
      fun i => (h₁ i).trans (nativeMIPRETapeBit_eq b i), hacc⟩
  · rintro ⟨a, b, h₀, h₁, hacc⟩
    have ht₀ (i : Fin (2 ^ W)) : b₀ i = tapeBits a.val i :=
      (h₀ i).trans (nativeMIPRETapeBit_eq a.val i).symm
    have ht₁ (i : Fin (2 ^ W)) : b₁ i = tapeBits b.val i :=
      (h₁ i).trans (nativeMIPRETapeBit_eq b.val i).symm
    obtain ⟨w₂, w₃, w₄, hsat⟩ := (hsource b₀ b₁).mpr
      ⟨a.val, b.val, a.2, b.2, ht₀, ht₁, hacc⟩
    let v : Fin 5 → Fin (2 ^ W) → Bool := ![b₀,b₁,w₂,w₃,w₄]
    exact ⟨v, rfl, rfl, (nativeMIPREFormula_sat C W v).mp hsat⟩

set_option maxRecDepth 6000 in
noncomputable def nativeMIPREPaddedAnswerCircuit (D : Decider) (n T Q σ : ℕ)
    (left : BinaryWord (Fin k) → X × ℕ) (right : BinaryWord (Fin k) → Y × ℕ)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (hV : ∀ u, Valid D.prog n T Q σ (nativeBoolPacket (el (left u).1))
      (nativeBoolPacket (er (right u).1))) :
    AnswerCircuit
      (canonicalFiveLayout (nativeMIPREPaddedWidths T σ) (nativeMIPREPaddedGateBound n T Q σ))
      (fun u => ((nativeMIPREPaddedDrawSource D.prog n T Q σ left right el er).circuit u).1)
      (nativeMIPREPaddedAccept D n T left right el er) := by
  let gs := fun u => mipreRawGates (Pad.describe ((D.prog, n, T, Q, σ),
    nativeBoolPacket (el (left u).1), nativeBoolPacket (er (right u).1)))
  have hW := nativeMIPREPaddedGateBound_pos n T Q σ
  have hv (u : BinaryWord (Fin k)) :
      RawClauseGate.ValidList (gs u) (clauseInputCount (nativeMIPREPaddedWidths T σ)) := by
    unfold gs
    rw [nativeMIPREPaddedInputCount, ← nativeMIPREPaddedDescriber_arity D.prog n T Q σ
      (nativeBoolPacket (el (left u).1)) (nativeBoolPacket (er (right u).1))]
    exact mipreRawGates_valid _ (Pad.describe_wellFormed _)
  have hp (u : BinaryWord (Fin k)) : 0 < (gs u).length := by
    unfold gs
    rw [mipreRawGates_length]
    exact nativeMIPREPaddedDescriber_nonempty D.prog n T Q σ _ _
  have hlen (u : BinaryWord (Fin k)) : (gs u).length ≤ nativeMIPREPaddedGateBound n T Q σ := by
    unfold gs
    rw [mipreRawGates_length]
    exact Pad.describe_size_le D.prog n T Q σ _ _ (hV u)
  exact nativeSourceToAnswerCircuit _ hW gs _ hv hp hlen (two_mul_le_innerDim T σ)
    (two_mul_le_innerDim T σ) (nativeMIPREPaddedCircuitSpec D n T Q σ left right el er hV)

end Papers.LowTotalDegree.Tuple
