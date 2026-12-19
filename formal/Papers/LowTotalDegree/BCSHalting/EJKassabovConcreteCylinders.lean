module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderEvents
public import Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderShears
public import Papers.LowTotalDegree.BCSHalting.EJKassabovCutoffLimit
import Mathlib.Tactic

/-! Finite joint cylinders of the true monomial translations of the
rectangular subgroup. In particular, the identically zero binary
label is exactly the fixed subspace for the word cutoff. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovConcreteCylinders

open EJKassabovCylinder EJKassabovCylinderEvents EJKassabovCylinderShears
open EJKassabovRectangularAction EJKassabovMonomials HilbertSubgroupProjection
open CorrectedCodeMatrixAction

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance {N : ℕ} : Fintype (WordsBelow X N) := Fintype.ofFinite _

abbrev Positions (I J X : Type) (N : ℕ) := I × J × WordsBelow X N

def indexEquiv (N : ℕ) : Fin (Fintype.card (Positions I J X N)) ≃ Positions I J X N :=
  (Fintype.equivFin (Positions I J X N)).symm

variable (U : EJKassabovCylinderShears.EL I J X →* H ≃ₗᵢ[ℝ] H)

def observables (N : ℕ) (k : Fin (Fintype.card (Positions I J X N))) : H ≃ₗᵢ[ℝ] H :=
  let p := indexEquiv N k
  U (translation p.1 p.2.1 p.2.2.val)

theorem involutive_observables (N : ℕ) (k : Fin (Fintype.card (Positions I J X N))) :
    Function.Involutive (observables U N k) := by
  let p : Positions I J X N := indexEquiv N k
  intro v
  change U (translation p.1 p.2.1 p.2.2.val) (U (translation p.1 p.2.1 p.2.2.val) v) = v
  rw [← act_mul]
  change U (upper _ * upper _) v = _
  rw [upper_involutive, map_one]
  rfl

theorem commute_observables (N : ℕ) (k l : Fin (Fintype.card (Positions I J X N))) (v : H) :
    observables U N k (observables U N l v) = observables U N l (observables U N k v) := by
  let p : Positions I J X N := indexEquiv N k
  let q : Positions I J X N := indexEquiv N l
  change U (translation p.1 p.2.1 p.2.2.val) (U (translation q.1 q.2.1 q.2.2.val) v) =
    U (translation q.1 q.2.1 q.2.2.val) (U (translation p.1 p.2.1 p.2.2.val) v)
  rw [← act_mul, ← act_mul]
  unfold translation
  rw [(upper_commute _ _).eq]

def decodeLabel (N : ℕ) (f : Fin (Fintype.card (Positions I J X N)) → Bool) :
    Character I J X N := fun i j w => f ((indexEquiv N).symm (i, j, w))

def encodeLabel (N : ℕ) (f : Character I J X N) :
    Fin (Fintype.card (Positions I J X N)) → Bool :=
  fun i => let p := indexEquiv N i; f p.1 p.2.1 p.2.2

theorem hasCharacter_iff_eig (N : ℕ) (f : Character I J X N) (v : H) :
    HasCharacter U N f v ↔ v ∈ eig (observables U N) (encodeLabel N f) := by
  constructor
  · intro h k
    let p : Positions I J X N := indexEquiv N k
    exact h p.1 p.2.1 p.2.2
  · intro h i j w
    let p : Positions I J X N := (i, j, w)
    let k := (indexEquiv N).symm p
    have hk : indexEquiv N k = p := (indexEquiv N).apply_symm_apply p
    have hp := h k
    change U (translation (indexEquiv N k).1 (indexEquiv N k).2.1 (indexEquiv N k).2.2.val) v =
      sign (f (indexEquiv N k).1 (indexEquiv N k).2.1 (indexEquiv N k).2.2) • v at hp
    rw [hk] at hp
    exact hp

omit [Fintype X] in
theorem fixed_cutoff_iff_zero_label (N : ℕ) (v : H) :
    v ∈ fixed U (EJKassabovCutoffLimit.cutoff N) ↔ HasCharacter U N (fun _ _ _ => false) v := by
  rw [EJKassabovCutoffLimit.cutoff, fixed_closure]
  constructor
  · intro h i j w
    change U (translation i j w.val) v = sign false • v
    rw [sign]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    exact h _ ⟨i, j, w.val, w.property, rfl⟩
  · rintro h _ ⟨i, j, w, hw, rfl⟩
    have he := h i j ⟨w, hw⟩
    change U (translation i j w) v = sign false • v at he
    simp only [sign, Bool.false_eq_true, ↓reduceIte, one_smul] at he
    exact he

end Papers.LowTotalDegree.BCSHalting.EJKassabovConcreteCylinders
