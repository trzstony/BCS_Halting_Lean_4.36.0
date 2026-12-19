module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawSupport
import Mathlib.Tactic

/-! An injective compact encoding of the literal private field draw.
The private tags are removed only when generating visible names. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawCodec

open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawSupport

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {m ℓ q s : ℕ} (e : F ≃ Fin q) (word : F ↪ List Bool)

def drawWire : Draw F m ℓ s → DrawWire
  | .line j l t => .inl (jobWire e word j, lineWire e l, word t)
  | .inner j t w u => .inr (.inl (jobWire e word j, (word t, pointWire word w), word u))
  | .outer j t w => .inr (.inr (jobWire e word j, word t, pointWire word w))

theorem drawWire_injective : Function.Injective (drawWire (m := m) (ℓ := ℓ) (s := s) e word) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [drawWire, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Prod.mk.injEq] at h
  · rcases h with ⟨hj, hl, ht⟩
    rw [jobWire_injective e word hj, lineWire_injective e hl, word.injective ht]
  · rcases h with ⟨hj, ⟨ht, hw⟩, hu⟩
    rw [jobWire_injective e word hj, word.injective ht, pointWire_injective word hw,
      word.injective hu]
  · rcases h with ⟨hj, ht, hw⟩
    rw [jobWire_injective e word hj, word.injective ht, pointWire_injective word hw]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawCodec
