module

public import Papers.LowTotalDegree.ProjectionPCPOuterPointChain
import Mathlib.Tactic

/-! Transfer the actual clause predicate through the mixed-state
whole-polynomial comparison and then through the two job decoders.
Only marginal and bipartite joint events are used. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPClauseEvents

open Matrix Cslib.Quantum Polynomial EndToEnd Finset
open BCSHalting RecoveryDistance
open ProjectionPCPCurves ProjectionPCPFieldCurves ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFirstLineDecode ProjectionPCPFirstLineAveraged
open ProjectionPCPFirstCurveChain ProjectionPCPFirstCurveCollision
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

open scoped Classical in
theorem prob_left_marginal {A B B' : Type} [Fintype A] [Fintype B] [Fintype B']
    (ρ : Density) (M : POVM A ι) (N : POVM B κ) (N' : POVM B' κ) (bad : A → Prop) :
    MixedBlock.prob ρ M N (fun a _ => bad a) = MixedBlock.prob ρ M N' (fun a _ => bad a) := by
  unfold MixedBlock.prob
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : bad a
  · simp only [ha, ite_true, ← Complex.re_sum, ← Matrix.trace_sum, ← sum_mul]
    have h (T : Type) [Fintype T] (N₀ : POVM T κ) :
        (∑ b, M.effect a ⊗ₖ N₀.effect b) = M.effect a ⊗ₖ (1 : Matrix κ κ ℂ) := by
      calc
        _ = M.effect a ⊗ₖ (∑ b, N₀.effect b) :=
          (map_sum (Matrix.kroneckerBilinear (R := ℂ) (M.effect a)) _ _).symm
        _ = _ := by rw [N₀.sum_effect]
    rw [h B N, h B' N']
  · simp [ha]

open scoped Classical in
theorem prob_right_marginal {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B]
    (ρ : Density) (M : POVM A ι) (M' : POVM A' ι) (N : POVM B κ) (bad : B → Prop) :
    MixedBlock.prob ρ M N (fun _ b => bad b) = MixedBlock.prob ρ M' N (fun _ b => bad b) := by
  unfold MixedBlock.prob
  rw [sum_comm, sum_comm (s := (univ : Finset A'))]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : bad b
  · simp only [hb, ite_true, ← Complex.re_sum, ← Matrix.trace_sum, ← sum_mul]
    have h (T : Type) [Fintype T] (M₀ : POVM T ι) :
        (∑ a, M₀.effect a ⊗ₖ N.effect b) = (1 : Matrix ι ι ℂ) ⊗ₖ N.effect b := by
      calc
        _ = (∑ a, M₀.effect a) ⊗ₖ N.effect b :=
          (map_sum ((Matrix.kroneckerBilinear (R := ℂ)).flip (N.effect b)) _ _).symm
        _ = _ := by rw [M₀.sum_effect]
    rw [h A M, h A' M']
  · simp [hb]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
local notation "Pt" => (Fin s → F)
variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def wordClauseOK (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (g : Pt → F) : Bool :=
  match j with
  | .inl _ => true
  | .inr (i, _) => decide (∃ k : Fin 3, read (g (moment s (C.outerNodes k))) = signs i k)

theorem clauseOK_restricted (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Pt) (g : Pt → F) (hg : g ∈ code F s s) :
    clauseOK C read signs j (restricted C j t w g) = wordClauseOK C read signs j g := by
  cases j with
  | inl l => rfl
  | inr jw =>
    have h (k : Fin 3) : (restricted C (.inr jw) t w g).eval (C.innerNodes k.succ) =
        g (moment s (C.outerNodes k)) := by
      rw [eval_restricted C hg]
      change g (point C.innerNodes (innerClausePoints C.outerNodes t) w (C.innerNodes k.succ)) = _
      rw [point_at_node C.innerNodes C.innerInjective]
      rfl
    simp_rw [clauseOK, wordClauseOK, h]

/-- Local form of the clause-failure transfer, before averaging the
private curve and parameter draws. -/
theorem clause_failure_le (P : Job F m ℓ → POVM (Pt → F) ι)
    (Q : Job F m ℓ → POVM (Pt → F) κ) (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Pt) (u : F) :
    MixedBlock.prob S.state (P j) (Q j) (fun f _ => wordClauseOK C read signs j f = false) ≤
      innerReject C S read signs j t w u +
        MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
          (fun a g => decodeAnswer a ≠ restricted C j t w g) + pairError S P Q j := by
  let A := curveAlice C S j t w
  let B := rightPoint S j (innerPoint C j t w u)
  let wordBad (g : Pt → F) := wordClauseOK C read signs j g = false
  let answerBad (a : Answer F s) := clauseOK C read signs j (decodeAnswer a) = false
  let disagree (a : Answer F s) (g : Pt → F) := decodeAnswer a ≠ restricted C j t w g
  have h₁ := prob_union_le S.positive (P j) (Q j) (bad := fun f _ => wordBad f)
    (bad₁ := fun _ g => wordBad g) (bad₂ := fun f g => f ≠ g) fun f g h => by
      by_cases e : f = g
      · exact Or.inl (e ▸ h)
      · exact Or.inr e
  rw [prob_right_marginal S.state (P j) A (Q j) wordBad] at h₁
  have h₂a := Tuple.prob_mono_supported S.positive A (Q j) (bad := fun _ g => wordBad g)
    (worse := fun a g => answerBad a ∨ disagree a g) fun a g _ hn hBad => by
      by_cases he : decodeAnswer a = restricted C j t w g
      · have hg : g ∈ code F s s := by by_contra hg; exact hn (hQ j g hg)
        exact Or.inl (by simpa only [answerBad, he, clauseOK_restricted C read signs j t w g hg]
          using hBad)
      · exact Or.inr he
  have h₂b := prob_union_le S.positive A (Q j) (bad := fun a g => answerBad a ∨ disagree a g)
    (bad₁ := fun a _ => answerBad a) (bad₂ := disagree) fun _ _ h => h
  rw [prob_left_marginal S.state A (Q j) B answerBad] at h₂b
  have h₃ : MixedBlock.prob S.state A B (fun a _ => answerBad a) ≤
      innerReject C S read signs j t w u :=
    prob_mono S.positive _ _ fun a b h => by
      simp [innerAccept, curveAccept, show clauseOK C read signs j (decodeAnswer a) = false from h]
  exact h₁.trans (add_le_add (h₂a.trans (h₂b.trans (add_le_add h₃ le_rfl))) le_rfl)

end Papers.LowTotalDegree.ProjectionPCPClauseEvents
