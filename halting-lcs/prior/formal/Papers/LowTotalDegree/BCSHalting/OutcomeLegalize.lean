module

public import Papers.LowTotalDegree.BCSHalting.GameTranspose
public import Papers.LowTotalDegree.BCSHalting.OutcomeRelabel
import Mathlib.Tactic

/-! Directed legalization and readout transport on the original spaces. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.OutcomeLegalize

open QuantumParallelRepetition OutcomeRelabel Finset

variable {X Y A A' B B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype A']
  [Fintype B] [Fintype B']

/-- Unlike a pullback equality, legalization needs only to preserve
acceptance on the support of the original question law. -/
theorem pushAlice_win_le {G : Game X Y A B} {H : Game X Y A' B}
    (S : Strategy G) (f : X → A → A')
    (hw : H.questionWeight = G.questionWeight)
    (hp : ∀ x y a b, 0 < G.questionWeight x y →
      G.predicate x y a b = true → H.predicate x y (f x a) b = true) :
    S.winProbability ≤ (pushAlice (G' := H) S f).winProbability := by
  classical
  unfold Strategy.winProbability
  rw [hw]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : G.questionWeight x y = 0
  · simp [h]
  have hpos := lt_of_le_of_ne (G.weight_nonneg x y) (Ne.symm h)
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  rw [sum_comm (s := (univ : Finset A)), sum_comm (s := (univ : Finset A'))]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_fiberwise univ (f x)
    (fun a => if G.predicate x y a b = true then S.outcomeProbability x y a b else 0)]
  refine sum_le_sum fun u _ => ?_
  rw [pushAlice_outcome]
  split
  · exact sum_le_sum fun a _ => by
      split
      · exact le_rfl
      · exact S.outcomeProbability_nonneg x y a b
  · rename_i hu
    apply le_of_eq
    apply sum_eq_zero
    intro a ha
    have hfa := (mem_filter.mp ha).2
    exact ite_eq_right fun hacc => hu (hfa ▸ hp x y a b hpos hacc)

/-- Same state, same two Hilbert spaces, and pushforwards on both sides. -/
noncomputable def pushBoth {G : Game X Y A B} {H : Game X Y A' B'}
    (S : Strategy G) (f : X → A → A') (g : Y → B → B') : Strategy H where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement x := pushPOVM (S.aliceMeasurement x) (f x)
  bobMeasurement y := pushPOVM (S.bobMeasurement y) (g y)

/-- Two-sided relabeling preserves every accepted outcome on supported
questions, and may turn rejected outcomes into accepted ones. -/
theorem pushBoth_win_le {G : Game X Y A B} {H : Game X Y A' B'}
    (S : Strategy G) (f : X → A → A') (g : Y → B → B')
    (hw : H.questionWeight = G.questionWeight)
    (hp : ∀ x y a b, 0 < G.questionWeight x y →
      G.predicate x y a b = true → H.predicate x y (f x a) (g y b) = true) :
    S.winProbability ≤ (pushBoth (H := H) S f g).winProbability := by
  let K : Game X Y A' B :=
    { questionWeight := H.questionWeight
      weight_nonneg := H.weight_nonneg
      weight_normalized := H.weight_normalized
      predicate := fun x y a b => H.predicate x y a (g y b) }
  let T := pushAlice (G' := K) S f
  have ht : S.winProbability ≤ T.winProbability :=
    pushAlice_win_le S f hw hp
  let T' := GameTranspose.swap T
  let U := pushAlice (G' := GameTranspose.transpose H) T' g
  have hu : T'.winProbability ≤ U.winProbability :=
    pushAlice_win_le T' g rfl (fun _ _ _ _ _ h => h)
  have hv := GameTranspose.swap_win U
  change (pushBoth (H := H) S f g).winProbability = U.winProbability at hv
  exact ht.trans ((GameTranspose.swap_win T ▸ hu).trans hv.ge)

/-- No attainment premise is needed to transport the unrestricted value. -/
theorem value_le {G : Game X Y A B} {H : Game X Y A' B'}
    (f : X → A → A') (g : Y → B → B')
    (hw : H.questionWeight = G.questionWeight)
    (hp : ∀ x y a b, 0 < G.questionWeight x y →
      G.predicate x y a b = true → H.predicate x y (f x a) (g y b) = true) :
    entangledValue G ≤ entangledValue H := by
  unfold entangledValue
  by_cases h : (Set.range (Strategy.winProbability (G := G))).Nonempty
  · apply csSup_le h
    rintro _ ⟨S, rfl⟩
    exact (pushBoth_win_le S f g hw hp).trans
      (le_csSup (winProbabilities_bddAbove H) ⟨pushBoth S f g, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    exact entangledValue_nonneg H

omit [Fintype B] [Fintype B'] [Fintype X] [Fintype Y] in
/-- A scalar readout pulls back exactly along a pushforward, separately from
what happens to the winning predicate. -/
theorem pushPOVM_readout {d : Type} [Fintype d] [DecidableEq d]
    (M : POVM A d) (f : A → A') (w : A' → ℂ) :
    (∑ u, w u • (pushPOVM M f).effect u) = ∑ a, w (f a) • M.effect a := by
  classical
  unfold pushPOVM
  rw [← sum_fiberwise univ f (fun a => w (f a) • M.effect a)]
  refine sum_congr rfl fun u _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

end Papers.LowTotalDegree.BCSHalting.OutcomeLegalize
