import NativeGeneralComparison
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparisonHonest
import Mathlib.Tactic

/-! Honest comparison labels using the caller's actual residue field, grid and
legal-view coordinate charts. The proofs use the sampler's support directly. -/
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted Matrix
open CVYBase (Binary Bits bitCoordinates pulledMask)
open HaltingLCSCodeView
open HaltingLCSCodeRelations (namedComparisonWord_trivial)
open CVYFullWordWalk (eval)

noncomputable section

variable {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {k m s n : ℕ} {V : Views k R}
variable (C : Chart F s V)
variable (g : Binary n →ₗ[Bit] Word k)
variable (hlegal : ∀ a r, restrict V r (g a) ∈ V.legal r)
variable (A : AliceQuestion F k m s → Word k →ₗ[Bit] Coefficients F s)
variable (B : BobFieldQuestion F k m s → Word k →ₗ[Bit] F)

def honestLeft : (a : AQuestion F k m s R) → Binary n →ₗ[Bit] Bits (IxA C a)
  | .inl a => C.coeff.toLinearMap.comp ((A a).comp g)
  | .inr r =>
    (C.legal r).toLinearMap.comp
      (((LinearMap.pi fun j => LinearMap.proj (V.index r j)).comp g).codRestrict
        (V.legal r) (fun a => hlegal a r))

def honestRight : (b : BobQuestion F k m s) → Binary n →ₗ[Bit] Bits (IxB C b)
  | .inl b => C.field.toLinearMap.comp ((B b).comp g)
  | .inr i => bitCoordinates.toLinearMap.comp ((LinearMap.proj i).comp g)

def labelOf : Named C m → Binary n
  | .inl ⟨a,t⟩ => pulledMask (honestLeft C g hlegal A a) t.val
  | .inr ⟨b,t⟩ => pulledMask (honestRight C g B b) t.val

theorem label_bitTag {l : ℕ} (v : Fin l → Binary n) (input : Fin l → Fin k)
    (hinput : ∀ a j, g a (input j) = a ⬝ᵥ v j) (j : Fin l) :
    labelOf C g hlegal A B (bitTag C m (input j)) = v j := by
  classical
  funext i
  have h := hinput (Pi.single i (1 : Bit)) j
  change ((CVYBase.maskFunctional (fun _ : Unit => 1)).comp
    (honestRight C g B (.inr (input j)))) (Pi.single i 1) = v j i
  change (fun _ : Unit => g (Pi.single i 1) (input j)) ⬝ᵥ (fun _ : Unit => (1 : Bit)) = v j i
  rw [dotProduct, Fintype.sum_unique, mul_one, h, single_dotProduct, one_mul]

theorem honest_comparison {t : CombinedTest V F m s} (x : Binary n)
    (hAccept : ∀ u, t = Sum.inl u →
      bitAccepts C.lambda (fun a => A a (g x)) (fun b => B b (g x)) (g x) u) :
    leftCompare C t (honestLeft C g hlegal A (combinedAlice V t) x) =
      rightCompare C t (honestRight C g B (combinedBob V t) x) := by
  rcases t with ⟨⟨a,b,u⟩ | ⟨a,i⟩⟩ | ⟨r,j⟩
  · have he := hAccept _ rfl
    change coefficientEval s u (A a (g x)) = B b (g x) at he
    change C.field (coefficientEval s u (C.coeff.symm (C.coeff (A a (g x))))) =
      C.field (B b (g x))
    rw [LinearEquiv.symm_apply_apply, he]
  · have he := hAccept _ rfl
    change C.lambda (coefficientEval s 0 (A a (g x))) = g x i at he
    change bitCoordinates (C.lambda (coefficientEval s 0 (C.coeff.symm
      (C.coeff (A a (g x)))))) = bitCoordinates (g x i)
    rw [LinearEquiv.symm_apply_apply, he]
  · change bitCoordinates (((C.legal r).symm
      (C.legal r ⟨restrict V r (g x), hlegal x r⟩)).val j) = bitCoordinates (g x (V.index r j))
    rw [LinearEquiv.symm_apply_apply]
    rfl

theorem fourierWord_honest (δ : PMF (CombinedTest V F m s))
    (hAccept : ∀ x u, Sum.inl u ∈ δ.support →
      bitAccepts C.lambda (fun a => A a (g x)) (fun b => B b (g x)) (g x) u)
    {r : CVYFullWordWalk.Word (Named C m)} (hr : r ∈ (fourierLaw C δ).support) :
    eval (fun j => Multiplicative.ofAdd (labelOf C g hlegal A B j)) r = 1 := by
  obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  rcases d with ⟨t,w,a,b⟩
  unfold fourierDrawLaw at hd
  obtain ⟨t', ht', hsame⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
  obtain ⟨w', _, hsame'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsame
  obtain ⟨a', _, hsame''⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsame'
  obtain ⟨b', _, h⟩ := (PMF.mem_support_map_iff _ _ _).mp hsame''
  have htt : t' = t := congrArg Sigma.fst h
  have ht : t ∈ δ.support := htt ▸ ht'
  exact namedComparisonWord_trivial (labelOf C g hlegal A B) (leftTag C (combinedAlice V t))
    (rightTag C (combinedBob V t)) (honestLeft C g hlegal A (combinedAlice V t))
    (honestRight C g B (combinedBob V t)) (leftCompare C t) (rightCompare C t)
    (fun _ => rfl) (fun _ => rfl) (fun x => honest_comparison C g hlegal A B x
      (fun u h => hAccept x u (h ▸ ht))) w a b

omit [Algebra Bit F] in
theorem inl_mem_combined_support {p : PMF R} {ξ : PMF (Fin k)} {locations : Fin k → Point F m}
    {hm : 0 < m} {hs : 0 < s} {t : BitTest F k m s}
    (ht : Sum.inl t ∈ (combinedLaw V p ξ locations hm hs).support) :
    t ∈ (testLaw ξ locations hm hs).support := by
  unfold combinedLaw at ht
  obtain ⟨branch, _, hbranch⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  cases branch
  · simp only [Bool.false_eq_true, ite_false] at hbranch
    obtain ⟨r, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hbranch
    obtain ⟨j, _, hj⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    cases hj
  · simp only [ite_true] at hbranch
    obtain ⟨q, hq, hqq⟩ := (PMF.mem_support_map_iff _ _ _).mp hbranch
    cases hqq
    exact hq

theorem grid_accepts_on_support {h : ℕ} {nodes : Fin h → F}
    (hn : Function.Injective nodes) {labels : Fin k → Fin m → Fin h}
    (hl : Function.Injective labels) (lambda : F →ₗ[Bit] Bit) (hfun : lambda 1 = 1)
    {p : PMF R} {ξ : PMF (Fin k)} {hm : 0 < m} {hs : 0 < bitLiftWidth (gridDegree h m)}
    (x : Word k) {t : BitTest F k m (bitLiftWidth (gridDegree h m))}
    (ht : Sum.inl t ∈ (combinedLaw V p ξ (gridPoint nodes ∘ labels) hm hs).support) :
    bitAccepts lambda (fun a => gridHonestAlice nodes labels a x)
      (fun b => gridHonestBob nodes labels b x) x t := by
  have ht' := inl_mem_combined_support ht
  change t ∈ ((drawLaw ξ hm hs).map (testForDraw (gridPoint nodes ∘ labels))).support at ht'
  obtain ⟨draw, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht'
  exact gridHonest_accepts_draw hn hl lambda hfun x draw

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.grid_accepts_on_support
#print axioms HaltingLCS.NativeGeneralComparison.fourierWord_honest
