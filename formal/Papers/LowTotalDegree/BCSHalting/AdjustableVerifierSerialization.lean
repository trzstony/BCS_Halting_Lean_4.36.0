module

public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSoundness
public import Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows

/-! Only the rational coefficients change in the executable code. The
fixed slope permutation and all three row generators are shared with the
audited 0.914 verifier. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSerialization

open QuantumParallelRepetition ThreeVariableVerifierCore
open RationalVerifierCode RationalComparisonRows RationalLocalRows
open VerifierSlopeRenaming AdjustableVerifierSoundness

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {b k q : ℕ}

def codeAt (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    Code (SerializedRevisedVerifier.Index (F := F) (b := b) D) (Variable (F := F) D) :=
  mix (RationalComparisonRows.code T D hb) (leftCode e D) (rightCode e D hk)
    (1 - α) (α / 2) (α / 2) (sub_nonneg.mpr hα₁.le)
    (div_nonneg hα.le (by norm_num)) (div_nonneg hα.le (by norm_num)) (by ring)

noncomputable abbrev rationalAt (e : F ≃ Fin q) (T : TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :=
  RationalVerifierCode.sampler (codeAt e T D hb hk α hα hα₁)

open SerializedRevisedVerifier (indexEquiv)

theorem mass_eq (e : F ≃ Fin q) (T : TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (i : SerializedRevisedVerifier.Index (F := F) (b := b) D × Fin 3) :
    (VerifierCodeRenaming.sampler (varPerm e D) (rationalAt e T D hb hk α hα hα₁)).mass i =
      (samplerAt (F := F) D hb hk α hα hα₁).mass (indexEquiv e D i) := by
  rcases i with ⟨i | ⟨x, l, p⟩ | ⟨y, l, p⟩, j⟩
  · change ((↑((1 - α) * rowMass D i / 3)) : ℝ) =
      (1 - (α : ℝ)) * ConcreteComparisonVerifier.mass D (RationalComparisonRows.indexEquiv (i, j))
    rw [mul_div_assoc, Rat.cast_mul, cast_mass D (i, j), Rat.cast_sub, Rat.cast_one]
  · change ((↑((α/2) * leftMass D ⟨x, l, p⟩ / 3)) : ℝ) =
      ((α : ℝ)/2) * (LocalVerifierSampler.xMass D x * LocalVerifierSampler.drawMass
        (l, changePair e l p, j))
    rw [mul_div_assoc, Rat.cast_mul, cast_leftMass D ⟨x, l, p⟩ j, Rat.cast_div, Rat.cast_ofNat]
    rfl
  · change ((↑((α/2) * rightMass D (y, l, p) / 3)) : ℝ) =
      ((α : ℝ)/2) * (LocalVerifierSampler.yMass D y * LocalVerifierSampler.drawMass
        (l, changePair e l p, j))
    rw [mul_div_assoc, Rat.cast_mul, cast_rightMass D (y, l, p) j, Rat.cast_div, Rat.cast_ofNat]
    rfl

theorem renamed_game_eq (e : F ≃ Fin q) (T : TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    game (VerifierCodeRenaming.sampler (varPerm e D) (rationalAt e T D hb hk α hα hα₁)) =
      verifier (F := F) D hb hk α hα hα₁ := by
  have hrow (i : SerializedRevisedVerifier.Index (F := F) (b := b) D × Fin 3) :
      (VerifierCodeRenaming.sampler (varPerm e D) (rationalAt e T D hb hk α hα hα₁)).row i =
        (samplerAt (F := F) D hb hk α hα hα₁).row (indexEquiv e D i) :=
    SerializedRevisedVerifier.row_eq e T D hb hk i
  have hslot (i : SerializedRevisedVerifier.Index (F := F) (b := b) D × Fin 3) :
      (VerifierCodeRenaming.sampler (varPerm e D) (rationalAt e T D hb hk α hα hα₁)).slot i =
        (samplerAt (F := F) D hb hk α hα hα₁).slot (indexEquiv e D i) :=
    SerializedRevisedVerifier.slot_eq e T D hb hk i
  apply game_eq_of_equiv _ _ (indexEquiv e D) (mass_eq e T D hb hk α hα hα₁) hrow
  intro i
  rw [hslot i, hrow i]

theorem value_eq (e : F ≃ Fin q) (T : TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    entangledValue (game (rationalAt e T D hb hk α hα hα₁)) =
      entangledValue (verifier (F := F) D hb hk α hα hα₁) := by
  rw [← renamed_game_eq e T D hb hk α hα hα₁]
  exact (VerifierCodeRenaming.value_eq (varPerm e D)).symm

variable [Encodable X] [Encodable Y]

set_option synthInstance.maxSize 512 in
def serialize (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    List VerifierWireFormat.WireRow :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  VerifierWireFormat.serialize (codeAt e T D hb hk α hα hα₁)

end Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSerialization
