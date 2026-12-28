import NativeRevisionConsequencesTraceSignedPermutation
import Papers.LowTotalDegree.BCSHalting.HaltingFiniteCompleteness

/-! Strengthen the existing finiteWitness_linearSolution construction
with signed-permutation witnesses. The algebraic row proof is adapted
from Papers.LowTotalDegree.BCSHalting.HaltingFiniteCompleteness, with
identical liftVal matrices and exact same relators and conjugacies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceBaseSigned
open Classical Equiv Equiv.Perm Finset Matrix
open Papers.LowTotalDegree.BCSHalting
open HaltingLinearCompiler HaltingInvolutions HaltingConjugacyWords
open HaltingMarkerRepresentation BaseGame BaseSpectral BaseSlofstraCompiler
open BaseSlofstraForward QuantumParallelRepetition
open NativeRevisionConsequencesTraceSignedPermutation
noncomputable section
variable {I K Q : Type} (rels : K → List I)
variable [Group Q] [Fintype Q] [DecidableEq Q]

omit [Group Q] in
private theorem regular_reflects {p : WitnessGroup Q} (h : p * p = 1) :
    IsReflection (regularMatrix p) := by
  have hpp : leftRegular p * leftRegular p = 1 := by rw [← map_mul, h, map_one]
  change IsReflection (((leftRegular p)⁻¹).permMatrix ℂ)
  rw [inv_eq_of_mul_eq_one_right hpp]
  exact perm_reflects _ hpp

private theorem regular_signed (p : WitnessGroup Q) : SignedPermutation (regularMatrix p) := by
  change SignedPermutation (((leftRegular p)⁻¹).permMatrix ℂ)
  refine ⟨(leftRegular p)⁻¹, fun _ => false, fun i j => ?_⟩
  by_cases h : (leftRegular p)⁻¹ i = j <;> simp [Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,NativeRevisionConsequencesTraceSignedPermutation.sign,h]
  exact h

private theorem exchange_signed (p : Equiv.Perm (WitnessGroup Q)) : SignedPermutation (exchange p) := by
  let s (i : WitnessGroup Q) : Bool := decide (¬ Fintype.equivFin (WitnessGroup Q) i <
    Fintype.equivFin (WitnessGroup Q) (p i))
  have he : exchange p = Matrix.diagonal (fun i => NativeRevisionConsequencesTraceSignedPermutation.sign (s i)) := by
    unfold exchange
    congr 1
    funext i
    by_cases h : Fintype.equivFin (WitnessGroup Q) i <
        Fintype.equivFin (WitnessGroup Q) (p i) <;> simp [exchangeSign,s,NativeRevisionConsequencesTraceSignedPermutation.sign,h]
  rw [he]
  refine ⟨Equiv.refl _,s,fun i j => ?_⟩
  by_cases h : i = j <;> simp [h]

private theorem regular_marker_signed {j : WitnessGroup Q} (h : j * j = 1) (hne : j ≠ 1) :
    ∃ T J' : MPerm Q, IsReflection T ∧ IsReflection J' ∧
      Commute (regularMatrix j) J' ∧ regularMatrix j * J' = -1 ∧
      T * regularMatrix j * T = J' ∧ SignedPermutation T ∧ SignedPermutation J' := by
  let p := leftRegular j
  have hp : p * p = 1 := by rw [← map_mul, h, map_one]
  have hf (i : WitnessGroup Q) : p i ≠ i := by
    intro hi
    have he : j * i = 1 * i := hi.trans (one_mul i).symm
    exact hne (mul_right_cancel he)
  have he : regularMatrix j = p.permMatrix ℂ := by
    change ((leftRegular j)⁻¹).permMatrix ℂ = _
    rw [inv_eq_of_mul_eq_one_right hp]
  have hJ := regular_reflects (Q := Q) h
  refine ⟨exchange p, -regularMatrix j, exchange_reflects p, ⟨?_,?_⟩,?_,?_,?_,
    exchange_signed p,neg_signed (regular_signed j)⟩
  · rw [star_neg,hJ.1]
  · rw [neg_mul_neg,hJ.2]
  · exact (Commute.refl _).neg_right
  · rw [mul_neg,hJ.2]
  · rw [he]
    exact exchange_conj p hp hf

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
theorem finiteWitness_linearSolution_signed [DecidableEq I] [DecidableEq K]
    (x : I → Q) (hInv : ∀ i, x i * x i = 1) (hRel : ∀ r, eval x (rels r) = 1)
    (j : I) (hMark : x j ≠ 1) :
    ∃ A : Solution (rowLayout rels j) (MPerm Q),
      (∀ k, (conjugacy rels j k).Holds A.val) ∧ (∀ v, SignedPermutation (A.val v)) := by
  obtain ⟨d₁, d₂, h₁, h₂, hd⟩ := two_involutions (twist (Q := Q))
  have hp : firstHom (x j) * firstHom (x j) = 1 := by rw [← map_mul, hInv, map_one]
  obtain ⟨T, J', ht, hj, hc, hJJ, hTJ, hTS,hJS⟩ := regular_marker_signed hp (firstHom_ne_one hMark)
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
  refine ⟨S, ?_, ?_⟩
  · rintro (i | ⟨i,b⟩ | ⟨r,b,i⟩ | _)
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
  · intro v
    cases v
    all_goals first | exact hTS | exact hJS | exact regular_signed _

end
end HaltingLCS.NativeRevisionConsequencesTraceBaseSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceBaseSigned.finiteWitness_linearSolution_signed
