module

public import Papers.LowTotalDegree.BCSHalting.VerifierCodeRenaming
public import Papers.LowTotalDegree.BCSHalting.VerifierLineChange
public import Papers.LowTotalDegree.BCSHalting.RationalLocalRows
public import Papers.LowTotalDegree.BCSHalting.RationalComparisonRows

/-! The canonical parametrization only renames private slope variables.
All point-variable names, hence all comparison equations, stay fixed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VerifierSlopeRenaming

open ThreeVariableVerifierCore VerifierCodeRenaming VerifierLineChange
open LocalVerifierSampler (Line DistinctPair leftAddress rightAddress)
open ConcreteComparisonVerifier ComparisonRowSampling

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype X] [Fintype Y] {n b k q : ℕ}

noncomputable def slopePerm (e : F ≃ Fin q) (l : Finset (Fin n → F)) :
    TraceIndex F ≃ TraceIndex F :=
  if h : l ∈ EndToEnd.lines then
    let W := changeOf e (⟨l, h⟩ : Line F n)
    slopeMap W.scale W.scale_pos
  else Equiv.refl _

theorem slopePerm_line (e : F ≃ Fin q) (l : Line F n) :
    slopePerm e l.val = slopeMap (changeOf e l).scale (changeOf e l).scale_pos := by
  rw [slopePerm, dite_eq_left l.property]

def permPair {L U : Type} (f : L → U ≃ U) : L × U ≃ L × U where
  toFun a := (a.1, f a.1 a.2)
  invFun a := (a.1, (f a.1).symm a.2)
  left_inv a := Prod.ext rfl ((f a.1).symm_apply_apply _)
  right_inv a := Prod.ext rfl ((f a.1).apply_symm_apply _)

noncomputable def varPerm (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) :
    Variable (F := F) D ≃ Variable (F := F) D :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr
    ((Equiv.sigmaCongrRight fun _ => permPair (slopePerm e)).sumCongr
      ((Equiv.refl Y).prodCongr (permPair (slopePerm e)))))

theorem leftAddress_rename (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (x : X)
    (l : Line F (D.width x + 1))
    (a : ((Fin (D.width x + 1) → F) × TraceIndex F) ⊕ TraceIndex F) :
    varPerm e D (leftAddress D x l.val a) =
      leftAddress D x l.val
        (Sum.map id (slopeMap (changeOf e l).scale (changeOf e l).scale_pos) a) := by
  cases a with
  | inl p => rfl
  | inr w =>
    change leftSlope D x l.val (slopePerm e l.val w) = _
    rw [slopePerm_line]
    rfl

theorem rightAddress_rename (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (y : Y)
    (l : Line F k) (a : ((Fin k → F) × TraceIndex F) ⊕ TraceIndex F) :
    varPerm e D (rightAddress D y l.val a) =
      rightAddress D y l.val
        (Sum.map id (slopeMap (changeOf e l).scale (changeOf e l).scale_pos) a) := by
  cases a with
  | inl p => rfl
  | inr w =>
    change rightSlope D y l.val (slopePerm e l.val w) = _
    rw [slopePerm_line]
    rfl

noncomputable def changePair (e : F ≃ Fin q) (l : Line F n) : DistinctPair F ≃ DistinctPair F :=
  let W := changeOf e l
  pairMap W.scale W.shift W.scale_pos

theorem leftRow_rename [CharP F 2] (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k)
    (x : X) (l : Line F (D.width x + 1)) (p : DistinctPair F) :
    renameEquation (varPerm e D)
      (CanonicalVerifierLines.equation e l p (leftAddress D x l.val)) =
      LocalVerifierSampler.equation l (changePair e l p) (leftAddress D x l.val) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (varPerm e D) (leftAddress D x l.val
    (CanonicalVerifierLines.address e l (LocalVerifierSampler.entry p i))) =
      leftAddress D x l.val
        (LocalVerifierSampler.address l (LocalVerifierSampler.entry (changePair e l p) i))
  rw [leftAddress_rename, changePair, entry_map, address_map]

theorem rightRow_rename [CharP F 2] (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k)
    (y : Y) (l : Line F k) (p : DistinctPair F) :
    renameEquation (varPerm e D)
      (CanonicalVerifierLines.equation e l p (rightAddress D y l.val)) =
      LocalVerifierSampler.equation l (changePair e l p) (rightAddress D y l.val) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (varPerm e D) (rightAddress D y l.val
    (CanonicalVerifierLines.address e l (LocalVerifierSampler.entry p i))) =
      rightAddress D y l.val
        (LocalVerifierSampler.address l (LocalVerifierSampler.entry (changePair e l p) i))
  rw [rightAddress_rename, changePair, entry_map, address_map]

theorem sendVar_rename (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (o : Outer F) (v : Key X Y F b k) :
    varPerm e D (sendVar D hb o v) = sendVar D hb o v := by
  rcases v with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

theorem compareRow_rename [Algebra (ZMod 2) F] (e : F ≃ Fin q)
    (T : RationalComparisonRows.TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (a : RationalComparisonRows.RowIndex X Y F b k) :
    renameEquation (varPerm e D) (RationalComparisonRows.eqRow T D hb a) =
      sendRow D hb a.1 a.2 := by
  rw [RationalComparisonRows.eqRow_eq]
  exact Prod.ext (funext fun _ => sendVar_rename e D hb _ _) rfl

end Papers.LowTotalDegree.BCSHalting.VerifierSlopeRenaming
