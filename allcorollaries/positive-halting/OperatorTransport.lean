import EmittedOperatorSolution
import PositiveHalting

/-! Transport positive finite-dimensional witnesses from named gadget
rows to the compact literal row array and the actual numeric emitter. -/

set_option autoImplicit false

namespace HaltingLCS.Positive

open Matrix ExplicitCompiler ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LocalWeighted HaltingLCSExtendSplits HaltingLCSRootWords
open HaltingGroupWitness (Word)
open Turing
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

private theorem noncommProd_map_domain {V W M : Type} [Monoid M]
    (F : W ↪ V) (s : Finset W) (f : V → M)
    (h₁ : ((s.map F : Finset V) : Set V).Pairwise (fun i j => Commute (f i) (f j)))
    (h₂ : (s : Set W).Pairwise (fun i j => Commute (f (F i)) (f (F j)))) :
    (s.map F).noncommProd f h₁ = s.noncommProd (f ∘ F) h₂ := by
  simp only [Finset.noncommProd, Finset.map_val, Multiset.map_map]

def renameOperator {X Y V W : Type} (D₁ : BaseGame.Layout X V)
    (D₂ : BaseGame.Layout Y W) (q : Y → X) (f : W ↪ V)
    (hs : ∀ y, (D₂.support y).map f = D₁.support (q y))
    (hr : ∀ y, D₂.rhs y = D₁.rhs (q y)) {m : ℕ}
    (A : BaseGame.OperatorSolution D₁ m) : BaseGame.OperatorSolution D₂ m where
  reflection := A.reflection ∘ f
  selfAdjoint j := A.selfAdjoint (f j)
  involutive j := A.involutive (f j)
  rowCommute y j hj t ht := A.rowCommute (q y) (f j)
    (hs y ▸ Finset.mem_map_of_mem f hj) (f t) (hs y ▸ Finset.mem_map_of_mem f ht)
  rowProduct y := by
    let F₁ := A.reflection
    let F₂ := F₁ ∘ f
    have hprod (s : Finset V) (h : (s : Set V).Pairwise (fun i j => Commute (F₁ i) (F₁ j)))
        (he : s = D₁.support (q y)) :
        s.noncommProd F₁ h = BaseSpectral.sign (D₁.rhs (q y)) • 1 := by
      subst s
      exact A.rowProduct (q y)
    let hV : (((D₂.support y).map f : Finset V) : Set V).Pairwise (fun i j => Commute (F₁ i) (F₁ j)) :=
      fun i hi j hj _ => A.rowCommute (q y) i (hs y ▸ hi) j (hs y ▸ hj)
    let hW : ((D₂.support y : Finset W) : Set W).Pairwise (fun i j => Commute (F₁ (f i)) (F₁ (f j))) :=
      fun i hi j hj hij => hV (Finset.mem_map_of_mem f hi) (Finset.mem_map_of_mem f hj)
        (f.injective.ne hij)
    change (D₂.support y).noncommProd F₂ hW = _
    rw [← noncommProd_map_domain f _ F₁ hV hW, hr]
    exact hprod _ hV (hs y)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- The output is the literal list, with the genuine row-occurrence
indices from the base serializer. The typed row/variable correspondence
is intentionally explicit: a native emitter must prove it. -/
theorem halting_emitted_solution (M : TM0.Machine Γ Λ) (input : List Γ)
    (halts : (TM0.eval M input).Dom) {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
    (rels : R → Word I) (W : Word I) (ν : R → ℚ)
    {r : ℕ} (hr : 4 < r) (names : I → HaltingLCSRootWords.Name r hr (Coeff M input))
    (hTested : ∀ j, Tested (↑(Submodule.span (ZMod 2) (relationCoefficients M input)))
      (renameWord names (rels j)))
    (i j : Index r) (hij : Allowed r hr i j)
    (hW : renameWord names W = relWord i j hij (markCoeff M input))
    (rows : Array BaseRow) (B k : ℕ) [Nonempty (Fin rows.size)]
    (hfit : Fits rows B) (hsort : Sorted rows)
    (q : Fin rows.size → uniformRow rels W ν)
    (f : Fin B ↪ GlobalVar rels W)
    (hs : ∀ y, ((ConcreteBaseLayout.layout rows B hfit hsort).support y).map f =
      (uniformLayout rels W ν).support (q y))
    (hb : ∀ y, (ConcreteBaseLayout.layout rows B hfit hsort).rhs y = (uniformLayout rels W ν).rhs (q y)) :
    ∃ d, 0 < d ∧ Nonempty (LiteralSolution (emit rows k) d) := by
  obtain ⟨m, hm, ⟨A⟩⟩ := halting_uniform_solution M input halts rels W ν hr names
    hTested i j hij hW
  exact ⟨m ^ k, Nat.pow_pos hm, ⟨literalSolution rows B hfit hsort k
    (renameOperator (uniformLayout rels W ν) (ConcreteBaseLayout.layout rows B hfit hsort) q f hs hb A)⟩⟩

end

end HaltingLCS.Positive
