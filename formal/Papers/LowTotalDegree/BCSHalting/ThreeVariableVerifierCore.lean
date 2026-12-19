module

public import Papers.LowTotalDegree.BCSHalting.SampledComparisonGame
public import Papers.LowTotalDegree.BCSHalting.AffineGameReuse
public import Mathlib.Data.Fintype.Powerset

/-! The decoder and comparison branches use the same actual variable names.
A supported question pair consists of an ordered equation and just one
of its variable names. No branch or sampled-slot coin is sent to Bob. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore

open QuantumParallelRepetition ProjectiveLegalRows SampledComparisonGame
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [Fintype X] [Fintype Y] {k : ℕ}

abbrev TraceIndex (F : Type) [Zero F] := {r : F // r ≠ 0}

/-- The two point-name families and the two line-private slope-name families. -/
abbrev Variable (D : AffineGameReuse.Data X Y k) :=
  (Σ x : X, (Fin (D.width x) → F) × F × TraceIndex F) ⊕
  ((Y × (Fin k → F) × TraceIndex F) ⊕
  ((Σ x : X, Finset (Fin (D.width x + 1) → F) × TraceIndex F) ⊕
  (Y × Finset (Fin k → F) × TraceIndex F)))

def left (D : AffineGameReuse.Data X Y k) (x : X)
    (h : Fin (D.width x) → F) (t : F) (r : TraceIndex F) : Variable (F := F) D :=
  .inl ⟨x, h, t, r⟩

def right (D : AffineGameReuse.Data X Y k) (y : Y)
    (s : Fin k → F) (r : TraceIndex F) : Variable (F := F) D :=
  .inr (.inl (y, s, r))

def leftSlope (D : AffineGameReuse.Data X Y k) (x : X)
    (l : Finset (Fin (D.width x + 1) → F)) (w : TraceIndex F) : Variable (F := F) D :=
  .inr (.inr (.inl ⟨x, l, w⟩))

def rightSlope (D : AffineGameReuse.Data X Y k) (y : Y)
    (l : Finset (Fin k → F)) (w : TraceIndex F) : Variable (F := F) D :=
  .inr (.inr (.inr (y, l, w)))

section Game

variable {V : Type} [Fintype V]

abbrev Equation (V : Type) := (Fin 3 → V) × Bool

open Classical in
/-- The semantic predicate depends just on the visible equation and variable. -/
noncomputable def accept (e : Equation V) (v : V) (a : Answer) (b : Bool) : Bool :=
  decide (parity3 a = e.2 ∧ ∃ i, e.1 i = v ∧ responseAtSlot a i = b)

omit [Fintype V] in
theorem accept_slot_eq (e : Equation V) (h : Function.Injective e.1) (i : Fin 3)
    (a : Answer) (b : Bool) :
    accept e (e.1 i) a b = decide (parity3 a = e.2 ∧ responseAtSlot a i = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accept, decide_eq_true_eq]
  constructor
  · rintro ⟨he, j, hj, hb⟩
    exact ⟨he, h hj ▸ hb⟩
  · rintro ⟨he, hb⟩
    exact ⟨he, i, rfl, hb⟩

/-- A finite hidden experiment issuing actual questions. Positive mass
may only be assigned to distinct-variable equations. -/
structure Sampler (I : Type) [Fintype I] (V : Type) where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  normalized : ∑ i, mass i = 1
  row : I → Equation V
  slot : I → Fin 3
  distinct : ∀ i, Function.Injective (row i).1

variable {I : Type} [Fintype I]

noncomputable def game (M : Sampler I V) : Game (Equation V) V Answer Bool where
  questionWeight := pushedWeight M.mass M.row (fun i => (M.row i).1 (M.slot i))
  weight_nonneg e v := Finset.sum_nonneg fun i _ => by
    split <;> first | exact M.nonneg i | exact le_rfl
  weight_normalized :=
    by simpa [M.normalized] using
      sum_pushedWeight M.mass M.row (fun i => (M.row i).1 (M.slot i)) (fun _ _ => 1)
  predicate := accept

/-- Restriction to any other question distribution does not change the
measurements, Hilbert spaces, or density matrix. -/
def reindex {A B X₁ Y₁ X₂ Y₂ : Type}
    [Fintype A] [Fintype B] [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    {G : Game X₁ Y₁ A B} (H : Game X₂ Y₂ A B) (S : Strategy G)
    (qx : X₂ → X₁) (qy : Y₂ → Y₁) : Strategy H where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement := S.aliceMeasurement ∘ qx
  bobMeasurement := S.bobMeasurement ∘ qy

theorem reindex_projective {A B X₁ Y₁ X₂ Y₂ : Type}
    [Fintype A] [Fintype B] [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    {G : Game X₁ Y₁ A B} (H : Game X₂ Y₂ A B) (S : Strategy G)
    (hS : GameDilation.IsProjective S) (qx : X₂ → X₁) (qy : Y₂ → Y₁) :
    GameDilation.IsProjective (reindex H S qx qy) :=
  ⟨fun x => hS.1 (qx x), fun y => hS.2 (qy y)⟩

noncomputable def pairScore {G : Game (Equation V) V Answer Bool}
    (S : Strategy G) (e : Equation V) (v : V) : ℝ :=
  ∑ a, ∑ b, if accept e v a b = true then S.outcomeProbability e v a b else 0

theorem pairScore_le_one {G : Game (Equation V) V Answer Bool}
    (S : Strategy G) (e : Equation V) (v : V) : pairScore S e v ≤ 1 := by
  unfold pairScore
  rw [← S.outcomeProbability_normalized e v]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  split <;> first | exact le_rfl | exact S.outcomeProbability_nonneg e v a b

theorem score_eq (M : Sampler I V) (S : Strategy (game M)) :
    S.winProbability = ∑ i, M.mass i * pairScore S (M.row i) ((M.row i).1 (M.slot i)) :=
  sum_pushedWeight M.mass M.row (fun i => (M.row i).1 (M.slot i)) (pairScore S)

open Classical in
theorem exists_legal_projective {G : Game (Equation V) V Answer Bool}
    (S : Strategy G) (hG : G.predicate = accept) :
    ∃ T : Strategy G, GameDilation.IsProjective T ∧
      (∀ e a, parity3 a ≠ e.2 → (T.aliceMeasurement e).effect a = 0) ∧
      S.winProbability ≤ T.winProbability := by
  apply exists_legal_projective_win_ge S (false, false, false) false
    (fun e a => parity3 a = e.2) (fun e => repairThreeAnswer e.2)
    (fun e => repairThreeAnswer_legal e.2)
  intro e v a b _ ha
  have h : parity3 a = e.2 := by
    rw [hG, accept] at ha
    exact (of_decide_eq_true ha).1
  rwa [repairThreeAnswer_eq_of_legal h]

end Game
end Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
