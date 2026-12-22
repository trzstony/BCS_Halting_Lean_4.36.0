module

public import Papers.LowTotalDegree.BCSHalting.UpstreamGame

import Mathlib.Tactic

@[expose] public section
set_option linter.style.whitespace false
namespace Papers.LowTotalDegree.BCSHalting.OutcomeRelabel

open QuantumParallelRepetition
open scoped ComplexOrder Kronecker

variable {A A' B X Y : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype X] [Fintype Y]

noncomputable def pushPOVM {d : Type} [Fintype d] [DecidableEq d]
    (M : POVM A d) (f : A → A') : POVM A' d := by
  classical
  refine ⟨fun t => ∑ s ∈ Finset.univ.filter (fun s => f s = t), M.effect s, ?_, ?_⟩
  · intro t
    exact Matrix.posSemidef_sum _ (fun s _ => M.positive s)
  · exact (Finset.sum_fiberwise Finset.univ f M.effect).trans M.complete

noncomputable def pushAlice {G : Game X Y A B} {G' : Game X Y A' B}
    (S : Strategy G) (f : X → A → A') : Strategy G' where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement x := pushPOVM (S.aliceMeasurement x) (f x)
  bobMeasurement := S.bobMeasurement

theorem sum_kronecker_left {d e R I : Type} [CommSemiring R]
    (s : Finset I) (M : I → Matrix d d R) (N : Matrix e e R) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

open Classical in
theorem pushAlice_outcome {G : Game X Y A B} {G' : Game X Y A' B}
    (S : Strategy G) (f : X → A → A') (x : X) (y : Y) (u : A') (b : B) :
    (pushAlice (G' := G') S f).outcomeProbability x y u b =
      ∑ a ∈ Finset.univ.filter (fun a => f x a = u), S.outcomeProbability x y a b := by
  classical
  have h :
      (pushAlice (G' := G') S f).jointEffect x y u b =
        ∑ a ∈ Finset.univ.filter (fun a => f x a = u), S.jointEffect x y a b := by
    change (∑ a ∈ Finset.univ.filter (fun a => f x a = u),
      (S.aliceMeasurement x).effect a) ⊗ₖ (S.bobMeasurement y).effect b =
      ∑ a ∈ Finset.univ.filter (fun a => f x a = u),
        (S.aliceMeasurement x).effect a ⊗ₖ (S.bobMeasurement y).effect b
    exact sum_kronecker_left _ _ _
  change (Matrix.trace (S.state.matrix * (show Matrix (S.Alice × S.Bob) (S.Alice × S.Bob) ℂ from
    (pushAlice (G' := G') S f).jointEffect x y u b))).re = _
  rw [h, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rfl

/-- The arbitrary-dimensional mixed state is retained, and each original
outcome accepted by the pullback predicate contributes unchanged. -/
theorem pushAlice_win {G : Game X Y A B} {G' : Game X Y A' B}
    (S : Strategy G) (f : X → A → A')
    (hw : G'.questionWeight = G.questionWeight)
    (hp : ∀ x y a b, G'.predicate x y (f x a) b = G.predicate x y a b) :
    (pushAlice (G' := G') S f).winProbability = S.winProbability := by
  classical
  unfold Strategy.winProbability
  rw [hw]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset A')),
    Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ (f x)
    (fun a => if G.predicate x y a b = true then S.outcomeProbability x y a b else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pushAlice_outcome]
  have hh (a : A) (ha : a ∈ Finset.univ.filter (fun a => f x a = u)) :
      G.predicate x y a b = G'.predicate x y u b := by
    rw [← hp, (Finset.mem_filter.mp ha).2]
  by_cases hz : G'.predicate x y u b = true
  · simp only [hz, ite_true]
    exact Finset.sum_congr rfl fun a ha => by simp [hh a ha, hz]
  · simp only [hz]
    exact (Finset.sum_eq_zero fun a ha => by rw [hh a ha, ite_eq_right hz]).symm

/-- Maps both ways preserving the accepted probability give identical
unrestricted entangled values, without any attainment premise. -/
theorem same_value {G : Game X Y A B} {G' : Game X Y A' B}
    (f : X → A → A') (g : X → A' → A)
    (hw : G'.questionWeight = G.questionWeight)
    (hf : ∀ x y a b, G'.predicate x y (f x a) b = G.predicate x y a b)
    (hg : ∀ x y a b, G.predicate x y (g x a) b = G'.predicate x y a b) :
    entangledValue G = entangledValue G' := by
  unfold entangledValue
  congr 1
  ext z
  constructor
  · rintro ⟨S,rfl⟩
    exact ⟨pushAlice S f, pushAlice_win S f hw hf⟩
  · rintro ⟨S,rfl⟩
    exact ⟨pushAlice S g, pushAlice_win S g hw.symm hg⟩

end Papers.LowTotalDegree.BCSHalting.OutcomeRelabel
