module

public import Papers.LowTotalDegree.TupleConditionalScheduler
public import Papers.LowTotalDegree.TupleSearchedAnswerSoundness
import Mathlib.Tactic

/-! The schedules of the answer-reduction corollary use the actual coefficient
bits of the searched executable arithmetic, and preserve its exact loss. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Finset DiagonalSampling Matrix EndToEnd Cslib.Quantum

variable {s : ℕ} {width : Fin 5 → ℕ} {S X Y ι κ : Type}
  [Fintype S] [DecidableEq S]

local notation "L" => canonicalFiveLayout width s
local notation "h" => wireCount width s
local notation "E" => fieldExponent (wireCount width s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount width s) s
local notation "Pt" => Fin (wireCount width s) → BinaryVerifierSymbol (wireCount width s) s
local notation "U" => BinaryWord S
local notation "D" => 4 * wireCount width s
local notation "Reply" => FiveAnswer Bits h D
local notation "Sym" => AnswerIndex h → Bits
local notation "Seed" => FiveSeedIndex S (Fin E) h

private theorem scheduler_get_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem scheduler_get_replicate {A : Type} {n : ℕ} (a : A) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt

theorem searchedBinaryCharacteristic (n q : ℕ)
    (modulus : Vector (ZMod 2) (fieldExponent n q + 1))
    (hv : searchBinaryModulus (fieldExponent n q) = some modulus) :
    letI := searchedExecutableBinaryField n q modulus hv
    CharP (BinaryVerifierSymbol n q) 2 := by
  let _ := searchedExecutableBinaryField n q modulus hv
  apply (CharP.charP_iff_prime_eq_zero (by decide)).mpr
  change residueNat _ 2 = residueZero (ZMod 2) _
  apply Vector.ext
  intro j hj
  change (residueNat (fieldExponent n q) 2).get ⟨j, hj⟩ = _
  change _ = (residueZero (ZMod 2) (fieldExponent n q)).get ⟨j, hj⟩
  simp only [residueNat, residueAdd, residueZero, scheduler_get_ofFn, scheduler_get_replicate,
    zero_add, ZModModule.add_self]

/-- The prime-field scalar multiplication uses the same bit coefficient
representation as the concrete symbol type, without an abstract field basis. -/
def searchedBinaryLinear (n q : ℕ)
    (modulus : Vector (ZMod 2) (fieldExponent n q + 1))
    (hv : searchBinaryModulus (fieldExponent n q) = some modulus) :
    letI := searchedExecutableBinaryField n q modulus hv
    letI := searchedBinaryCharacteristic n q modulus hv
    letI := ZMod.algebra (BinaryVerifierSymbol n q) 2
    BinaryVerifierSymbol n q ≃ₗ[ZMod 2] BinaryWord (Fin (fieldExponent n q)) := by
  letI := searchedExecutableBinaryField n q modulus hv
  letI := searchedBinaryCharacteristic n q modulus hv
  letI := ZMod.algebra (BinaryVerifierSymbol n q) 2
  exact
    { toEquiv := binarySymbolEquiv n q
      map_add' := by
        intro x y
        funext j
        change (residueAdd x y).get j = x.get j + y.get j
        exact scheduler_get_ofFn _ j
      map_smul' := by
        intro c x
        have hc : c = 0 ∨ c = 1 := (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c
        rcases hc with hc | hc
        · subst c
          rw [RingHom.id_apply, zero_smul, zero_smul]
          funext j
          change (residueZero (ZMod 2) (fieldExponent n q)).get j = 0
          exact scheduler_get_replicate _ j
        · subst c
          rw [RingHom.id_apply, one_smul, one_smul] }

/-- Exact experimental interface: the same raw draw feeds both observation
programs and the unchanged searched Boolean check, even at zero direction. -/
theorem searchedConditionalSchedule {ell : ℕ}
    (p₁ : ConditionalProgram S X ell) (p₂ : ConditionalProgram S Y ell)
    (hp₁ : p₁.Consumes univ) (hp₂ : p₂.Consumes univ)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus) :
    letI := searchedExecutableBinaryField h s modulus hv
    letI := searchedBinaryCharacteristic h s modulus hv
    letI := ZMod.algebra Bits 2
    let e := searchedBinaryLinear h s modulus hv
    let P := aliceQuestionStages e L p₁ p₂
    let Q := bobQuestionStages (ell := ell) e
    P.Consumes univ ∧ Q.Consumes univ ∧
      ∀ w : BinaryWord Seed,
        let q := fiveSeedDrawEquiv e w
        P.run w = fiveAliceQuestion L p₁.run p₂.run q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        Q.run w = (q.1, q.2.1) := by
  let _ := searchedExecutableBinaryField h s modulus hv
  let _ := searchedBinaryCharacteristic h s modulus hv
  let _ := ZMod.algebra Bits 2
  exact ⟨consumes_aliceQuestionStages _ _ _ _ hp₁ hp₂, consumes_bobQuestionStages _,
    fun w => ⟨run_aliceQuestionStages _ _ _ _ w, run_bobQuestionStages _ w⟩⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reindexing an average by a bijection is exact, including empty types. -/
theorem scheduler_uniform_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℝ) :
    avg (univ : Finset A) (fun a => f (e a)) = avg univ f := by
  simp only [avg, card_univ, Fintype.card_congr e]
  rw [Fintype.sum_equiv e _ f (fun _ => rfl)]

/-- Uniform draws from two bit registers use the product law. -/
theorem scheduler_uniform_prod {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (univ : Finset (A × B)) (fun p => f p.1 p.2) =
    avg univ (fun a => avg univ (f a)) := by
  simp only [avg, card_univ, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul,
    sum_div, div_div, mul_comm]

/-- The bit-level staged experiment and the native verifier have exactly the
same rejection probability, for every ambient state and every strategy. -/
theorem searchedConditionalSchedule_reject {ell : ℕ}
    (p₁ : ConditionalProgram S X ell) (p₂ : ConditionalProgram S Y ell)
    (G : U → CircuitCheck (Fin h) s)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (M : FiveQuestion L U X Y Bits → POVM Reply ι) (N : U → Pt → POVM Sym κ) :
    letI := searchedExecutableBinaryField h s modulus hv
    letI := searchedBinaryCharacteristic h s modulus hv
    letI := ZMod.algebra Bits 2
    let e := searchedBinaryLinear h s modulus hv
    avg univ (fun w : BinaryWord Seed =>
      let q := fiveSeedDrawEquiv e w
      let a := (aliceQuestionStages e L p₁ p₂).run w
      let b := (bobQuestionStages (ell := ell) e).run w
      MixedBlock.prob ρ (M a) (N b.1 b.2)
        (fun x y => ¬searchedBinaryWireVerifier G q.1 q.2.1 q.2.2.1 q.2.2.2 x y = true)) =
      searchedVerifierReject ρ G p₁.run p₂.run modulus hv M N := by
  let _ := searchedExecutableBinaryField h s modulus hv
  let _ := searchedBinaryCharacteristic h s modulus hv
  let _ := ZMod.algebra Bits 2
  let e := searchedBinaryLinear h s modulus hv
  let f (q : FiveDraw U Bits h) :=
    MixedBlock.prob ρ (M (fiveAliceQuestion L p₁.run p₂.run q.1 q.2.1 q.2.2.1 q.2.2.2))
      (N q.1 q.2.1)
      (fun x y => ¬searchedBinaryWireVerifier G q.1 q.2.1 q.2.2.1 q.2.2.2 x y = true)
  simp only [run_aliceQuestionStages, run_bobQuestionStages]
  change avg univ (fun w : BinaryWord Seed => f (fiveSeedDrawEquiv e w)) = _
  rw [scheduler_uniform_equiv]
  let e' : (Fin 8 × U × Pt × Pt) ≃ FiveDraw U Bits h :=
    { toFun q := (q.2.1, q.2.2.1, q.2.2.2, q.1)
      invFun q := (q.2.2.2, q.1, q.2.1, q.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← scheduler_uniform_equiv e' f]
  change avg univ (fun q : Fin 8 × U × Pt × Pt => f (q.2.1, q.2.2.1, q.2.2.2, q.1)) = _
  rw [scheduler_uniform_prod (fun t (q : U × Pt × Pt) => f (q.1, q.2.1, q.2.2, t))]
  have hproduct (t : Fin 8) :
      avg univ (fun q : U × Pt × Pt => f (q.1, q.2.1, q.2.2, t)) =
        avg univ (fun u : U => avg univ (fun z : Pt => avg univ (fun v : Pt => f (u,z,v,t)))) := by
    rw [scheduler_uniform_prod (fun u (q : Pt × Pt) => f (u,q.1,q.2,t))]
    apply congrArg (avg (univ : Finset U))
    funext u
    exact scheduler_uniform_prod (fun z v => f (u,z,v,t))
  simp only [hproduct, searchedVerifierReject]
  rfl

end Papers.LowTotalDegree.Tuple
