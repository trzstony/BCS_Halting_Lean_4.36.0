module

public import Papers.LowTotalDegree.BCSHalting.VerifierSlopeRenaming
public import Papers.LowTotalDegree.BCSHalting.ReweightedVerifierSoundness

/-! A rational, finite row-code interpretation of the revised verifier.
The executable row generator uses fixed numeric field labels and a fixed
Boolean trace table. Its acceptance law is exactly the audited verifier's
law under a permutation of private slope names. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open ConcreteComparisonVerifier RationalVerifierCode RationalLocalRows
open VerifierSlopeRenaming

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {b k q : ℕ}

abbrev Index (D : AffineGameReuse.Data X Y k) :=
  RationalComparisonRows.RowIndex X Y F b k ⊕ LeftRow (F := F) D ⊕ RightRow Y F k

abbrev AuditedIndex (D : AffineGameReuse.Data X Y k) :=
  Sample X Y F b k ⊕ LocalVerifierSampler.LeftSample (F := F) D ⊕
    LocalVerifierSampler.RightSample Y F k

def code (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    Code (Index (F := F) (b := b) D) (Variable (F := F) D) :=
  mix (RationalComparisonRows.code T D hb) (leftCode e D) (rightCode e D hk)
    (199/200) (1/400) (1/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def indexEquiv (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) :
    (Index (F := F) (b := b) D × Fin 3) ≃ AuditedIndex (F := F) (b := b) D where
  toFun
    | (.inl i, j) => .inl (RationalComparisonRows.indexEquiv (i, j))
    | (.inr (.inl ⟨x, l, p⟩), j) => .inr (.inl ⟨x, l, changePair e l p, j⟩)
    | (.inr (.inr (y, l, p)), j) => .inr (.inr (y, l, changePair e l p, j))
  invFun
    | .inl i => (.inl (RationalComparisonRows.indexEquiv.symm i).1,
      (RationalComparisonRows.indexEquiv.symm i).2)
    | .inr (.inl ⟨x, l, p, j⟩) => (.inr (.inl ⟨x, l, (changePair e l).symm p⟩), j)
    | .inr (.inr (y, l, p, j)) => (.inr (.inr (y, l, (changePair e l).symm p)), j)
  left_inv i := by
    rcases i with ⟨i | ⟨x, l, p⟩ | ⟨y, l, p⟩, j⟩
    · rfl
    · simp
    · simp
  right_inv i := by
    rcases i with (i | ⟨x, l, p, j⟩ | ⟨y, l, p, j⟩)
    · rfl
    · simp
    · simp

noncomputable abbrev audited (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    Sampler (AuditedIndex (F := F) (b := b) D) (Variable (F := F) D) :=
  ReweightedVerifierSoundness.revised D hb (LocalVerifierSampler.leftSampler D)
    (LocalVerifierSampler.rightSampler D hk)

noncomputable abbrev rational (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :=
  RationalVerifierCode.sampler (code e T D hb hk)

theorem row_eq (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (i : Index (F := F) (b := b) D × Fin 3) :
    (VerifierCodeRenaming.sampler (varPerm e D) (rational e T D hb hk)).row i =
      (audited D hb hk).row (indexEquiv e D i) := by
  rcases i with ⟨i | ⟨x, l, p⟩ | ⟨y, l, p⟩, j⟩
  · exact compareRow_rename e T D hb i
  · exact leftRow_rename e D x l p
  · exact rightRow_rename e D y l p

theorem slot_eq (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (i : Index (F := F) (b := b) D × Fin 3) :
    (VerifierCodeRenaming.sampler (varPerm e D) (rational e T D hb hk)).slot i =
      (audited D hb hk).slot (indexEquiv e D i) := by
  rcases i with ⟨i | ⟨x, l, p⟩ | ⟨y, l, p⟩, j⟩ <;> rfl

theorem mass_eq (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (i : Index (F := F) (b := b) D × Fin 3) :
    (VerifierCodeRenaming.sampler (varPerm e D) (rational e T D hb hk)).mass i =
      (audited D hb hk).mass (indexEquiv e D i) := by
  rcases i with ⟨i | ⟨x, l, p⟩ | ⟨y, l, p⟩, j⟩
  · change ((↑((199/200 : ℚ) * RationalComparisonRows.rowMass D i / 3)) : ℝ) =
      (199/200) * ConcreteComparisonVerifier.mass D (RationalComparisonRows.indexEquiv (i, j))
    rw [mul_div_assoc, Rat.cast_mul, RationalComparisonRows.cast_mass D (i, j)]
    norm_num
  · change ((↑((1/400 : ℚ) * leftMass D ⟨x, l, p⟩ / 3)) : ℝ) =
      (1/400) * (LocalVerifierSampler.xMass D x * LocalVerifierSampler.drawMass
        (l, changePair e l p, j))
    rw [mul_div_assoc, Rat.cast_mul, cast_leftMass D ⟨x, l, p⟩ j]
    norm_num [LocalVerifierSampler.drawMass]
  · change ((↑((1/400 : ℚ) * rightMass D (y, l, p) / 3)) : ℝ) =
      (1/400) * (LocalVerifierSampler.yMass D y * LocalVerifierSampler.drawMass
        (l, changePair e l p, j))
    rw [mul_div_assoc, Rat.cast_mul, cast_rightMass D (y, l, p) j]
    norm_num [LocalVerifierSampler.drawMass]

/-- Exact equality of the full pushed-forward question law and verifier
predicate, after the single pointwise permutation of private slope names. -/
theorem renamed_game_eq (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    game (VerifierCodeRenaming.sampler (varPerm e D) (rational e T D hb hk)) =
      ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk := by
  apply game_eq_of_equiv _ _ (indexEquiv e D) (mass_eq e T D hb hk) (row_eq e T D hb hk)
  intro i
  rw [slot_eq e T D hb hk, row_eq e T D hb hk]

theorem value_eq (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    entangledValue (game (rational e T D hb hk)) =
      entangledValue (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk) := by
  rw [← renamed_game_eq e T D hb hk]
  exact (VerifierCodeRenaming.value_eq (varPerm e D)).symm

/-- The renaming preserves attained perfection, not just the supremum. -/
theorem exists_perfect_iff (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    (∃ S : Strategy (game (rational e T D hb hk)), S.winProbability = 1) ↔
      ∃ S : Strategy (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk),
        S.winProbability = 1 := by
  rw [← renamed_game_eq e T D hb hk]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨VerifierCodeRenaming.forward (varPerm e D) S,
      (VerifierCodeRenaming.forward_win _ _).trans hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨VerifierCodeRenaming.back (varPerm e D) S,
      (VerifierCodeRenaming.back_win _ _).trans hS⟩

end Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier
