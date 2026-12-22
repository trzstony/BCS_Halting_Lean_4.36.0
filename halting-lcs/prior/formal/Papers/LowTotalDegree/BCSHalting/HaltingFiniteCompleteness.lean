module

public import Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! Finite completeness of all compiler steps once a finite group witness
with involutory letters and a nontrivial distinguished letter is given. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler

open Equiv Equiv.Perm Finset Matrix HaltingInvolutions HaltingConjugacyWords
open HaltingMarkerRepresentation BaseGame BaseSpectral BaseSlofstraCompiler
open BaseSlofstraForward QuantumParallelRepetition

variable {I K Q : Type} (rels : K → List I)
variable [Group Q] [Fintype Q] [DecidableEq Q]

abbrev MPerm (Q : Type) := Matrix (WitnessGroup Q) (WitnessGroup Q) ℂ

/-- The faithful left regular matrix representation. -/
def regularMatrix : WitnessGroup Q →* MPerm Q :=
  Matrix.permMatrixHom.comp leftRegular

omit [Group Q] in
private theorem regular_reflects {p : WitnessGroup Q} (h : p * p = 1) :
    IsReflection (regularMatrix p) := by
  have hpp : leftRegular p * leftRegular p = 1 := by rw [← map_mul, h, map_one]
  change IsReflection (((leftRegular p)⁻¹).permMatrix ℂ)
  rw [inv_eq_of_mul_eq_one_right hpp]
  exact perm_reflects _ hpp

omit [Group Q] in
private theorem regular_marker {p : WitnessGroup Q} (h : p * p = 1) (hne : p ≠ 1) :
    ∃ T J' : MPerm Q, IsReflection T ∧ IsReflection J' ∧
      Commute (regularMatrix p) J' ∧ regularMatrix p * J' = -1 ∧
      T * regularMatrix p * T = J' := by
  have hpp : leftRegular p * leftRegular p = 1 := by rw [← map_mul, h, map_one]
  have he : regularMatrix p = (leftRegular p).permMatrix ℂ := by
    change ((leftRegular p)⁻¹).permMatrix ℂ = _
    rw [inv_eq_of_mul_eq_one_right hpp]
  obtain ⟨T, J', _, ht, hj, hc, hp, hh⟩ := marker_extension p h hne
  exact ⟨T, J', ht, hj, by rw [he]; exact hc, by rw [he]; exact hp, by rw [he]; exact hh⟩

def liftVal (x : I → Q) (d₁ d₂ : WitnessGroup Q) (T J' : MPerm Q) : Var I K rels → MPerm Q
  | .t => T
  | .jprime => J'
  | v => regularMatrix (permVal rels x d₁ d₂ v)

private theorem liftVal_mid (x : I → Q) (d₁ d₂ : WitnessGroup Q) (T J' : MPerm Q)
    (r : K) (b : Bool) (i : Fin ((rels r).length + 1)) :
    liftVal rels x d₁ d₂ T J' (midVar rels r b i) =
      regularMatrix (permVal rels x d₁ d₂ (midVar rels r b i)) := by
  unfold midVar
  split <;> rfl

private theorem liftVal_b (x : I → Q) (d₁ d₂ : WitnessGroup Q) (T J' : MPerm Q) (i k : I) :
    liftVal rels x d₁ d₂ T J' (.b i k) =
      liftVal rels x d₁ d₂ T J' (.x i) * liftVal rels x d₁ d₂ T J' (.y k) :=
  map_mul regularMatrix _ _

private theorem liftVal_reflects (x : I → Q) (hInv : ∀ i, x i * x i = 1)
    {d₁ d₂ : WitnessGroup Q} (h₁ : d₁ * d₁ = 1) (h₂ : d₂ * d₂ = 1)
    {T J' : MPerm Q} (ht : IsReflection T) (hj : IsReflection J') (v : Var I K rels) :
    IsReflection (liftVal rels x d₁ d₂ T J' v) := by
  have h (v : Var I K rels) := regular_reflects (permVal_square rels x hInv h₁ h₂ v)
  cases v with
  | t => exact ht
  | jprime => exact hj
  | _ => exact h _

private theorem liftVal_b_product (x : I → Q) (hInv : ∀ i, x i * x i = 1)
    {d₁ d₂ : WitnessGroup Q} (h₁ : d₁ * d₁ = 1) (h₂ : d₂ * d₂ = 1)
    (T J' : MPerm Q) (i k : I) :
    liftVal rels x d₁ d₂ T J' (.x i) * liftVal rels x d₁ d₂ T J' (.y k) *
      liftVal rels x d₁ d₂ T J' (.b i k) = 1 := by
  rw [← liftVal_b]
  exact (regular_reflects (permVal_square rels x hInv h₁ h₂ (.b i k))).2

omit [Group Q] in
private theorem liftHolds {f : Var I K rels → WitnessGroup Q} {U : Var I K rels → MPerm Q}
    (c : Conjugacy (Var I K rels)) (ha : U c.conjugator = regularMatrix (f c.conjugator))
    (hb : U c.source = regularMatrix (f c.source)) (hc : U c.target = regularMatrix (f c.target))
    (h : c.Holds f) : c.Holds U := by
  unfold Conjugacy.Holds at *
  rw [ha, hb, hc, ← map_mul, ← map_mul, h]

private theorem triple_mem_commute {V R : Type} [DecidableEq V] [Monoid R]
    (U : V → R) (a b c : V)
    (p : Commute (U a) (U b)) (q : Commute (U a) (U c)) (r : Commute (U b) (U c))
    {u v : V} (hu : u ∈ ({a, b, c} : Finset V)) (hv : v ∈ ({a, b, c} : Finset V)) :
    Commute (U u) (U v) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  exacts [Commute.refl _, p, q, p.symm, Commute.refl _, r, q.symm, r.symm, Commute.refl _]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
-- The nested finite index matrix instances take extra heartbeats to elaborate.
/-- A finite exact involutory presentation with nontrivial distinguished
letter gives a positive-dimensional matrix solution of the signed
linear-plus-conjugacy compiler output, including its marker row. -/
theorem finiteWitness_linearSolution [DecidableEq I] [DecidableEq K]
    (x : I → Q) (hInv : ∀ i, x i * x i = 1) (hRel : ∀ r, eval x (rels r) = 1)
    (j : I) (hMark : x j ≠ 1) :
    ∃ A : Solution (rowLayout rels j) (MPerm Q),
      ∀ k, (conjugacy rels j k).Holds A.val := by
  obtain ⟨d₁, d₂, h₁, h₂, hd⟩ := two_involutions (twist (Q := Q))
  have hp : firstHom (x j) * firstHom (x j) = 1 := by rw [← map_mul, hInv, map_one]
  obtain ⟨T, J', ht, hj, hc, hJJ, hTJ⟩ := regular_marker hp (firstHom_ne_one hMark)
  let U := liftVal rels x d₁ d₂ T J'
  have hU := liftVal_reflects rels x hInv h₁ h₂ ht hj
  have hProd (i k : I) : U (.x i) * U (.y k) * U (.b i k) = 1 :=
    liftVal_b_product rels x hInv h₁ h₂ T J' i k
  let S : Solution (rowLayout rels j) (MPerm Q) := {
    val := U
    reflects := hU
    rowCommute := by
      rintro (⟨i,k⟩ | _) a ha b hb
      · change a ∈ ({Var.x i, Var.y k, Var.b i k} : Finset (Var I K rels)) at ha
        change b ∈ ({Var.x i, Var.y k, Var.b i k} : Finset (Var I K rels)) at hb
        obtain ⟨p, q, r⟩ := triple_commute (hU (.x i)) (hU (.y k)) (hU (.b i k)) (hProd i k)
        exact triple_mem_commute U (.x i) (.y k) (.b i k) p q r ha hb
      · change a ∈ ({Var.x j, Var.jprime} : Finset (Var I K rels)) at ha
        change b ∈ ({Var.x j, Var.jprime} : Finset (Var I K rels)) at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [Commute.refl _, hc, hc.symm, Commute.refl _]
    rowProduct := by
      rintro (⟨i,k⟩ | _)
      · let l : List (Var I K rels) := [.x i, .y k, .b i k]
        have hNodup : l.Nodup := by simp [l]
        change l.toFinset.noncommProd U _ = 1
        rw [Finset.noncommProd_toFinset l _ _ hNodup]
        simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ← mul_assoc] using hProd i k
      · let l : List (Var I K rels) := [.x j, .jprime]
        have hNodup : l.Nodup := by simp [l]
        change l.toFinset.noncommProd U _ = -1
        rw [Finset.noncommProd_toFinset l _ _ hNodup]
        simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          U, liftVal, permVal] using hJJ }
  refine ⟨S, ?_⟩
  rintro (i | ⟨i,b⟩ | ⟨r,b,i⟩ | _)
  · exact liftHolds rels _ rfl rfl rfl
      (permVal_conjugacies rels x hInv hRel h₁ h₂ hd j (.inl i))
  · cases b
    · exact liftHolds rels _ rfl rfl rfl
        (permVal_conjugacies rels x hInv hRel h₁ h₂ hd j (.inr (.inl (i, false))))
    · exact liftHolds rels _ rfl rfl rfl
        (permVal_conjugacies rels x hInv hRel h₁ h₂ hd j (.inr (.inl (i, true))))
  · exact liftHolds rels _ rfl (liftVal_mid rels x d₁ d₂ T J' r b i.succ)
      (liftVal_mid rels x d₁ d₂ T J' r b i.castSucc)
      (permVal_conjugacies rels x hInv hRel h₁ h₂ hd j (.inr (.inr ⟨r,b,i⟩)))
  · exact hTJ

instance compiledVarDecidableEq [DecidableEq I] [DecidableEq K] :
    DecidableEq (FinalVar (Var I K rels) (ConjIdx rels)) := by
  let _ : DecidableEq (ConjIdx rels) := inferInstanceAs (DecidableEq (ConjIdx rels))
  let _ : DecidableEq (NiceVar (Var I K rels) (ConjIdx rels)) := instDecidableEqNiceVar
  let _ : DecidableEq (Var I K rels ⊕ ConjIdx rels) := inferInstance
  exact instDecidableEqSixVar

set_option maxSynthPendingDepth 16 in
omit [Fintype Q] [DecidableEq Q] in
/-- Combine the finite permutation witness with both Slofstra doublings and
the EPR strategy. All layouts in the statement are the executable compilers. -/
theorem finiteWitness_exists_perfect [Finite Q] [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (x : I → Q) (hInv : ∀ i, x i * x i = 1) (hRel : ∀ r, eval x (rels r) = 1)
    (j : I) (hMark : x j ≠ 1) :
    ∃ T : Strategy (game (compile (rowLayout rels j) (conjugacy rels j))),
      T.winProbability = 1 := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨A, hA⟩ := finiteWitness_linearSolution rels x hInv hRel j hMark
  let f := Matrix.reindexRingEquiv ℂ (Fintype.equivFin (WitnessGroup Q))
  let A' := A.map f.toRingHom (fun _ => rfl)
  have hdim : 0 < Fintype.card (WitnessGroup Q) := Fintype.card_pos
  apply compile_exists_perfect hdim (conjugacy rels j) A'
  intro k
  unfold Conjugacy.Holds at *
  change f (A.val _) * f (A.val _) * f (A.val _) = f (A.val _)
  rw [← map_mul, ← map_mul, hA k]

end Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
