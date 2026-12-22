module

public import Papers.LowTotalDegree.TupleComposedBinaryDraw
public import Papers.LowTotalDegree.TupleSearchedAnswerReduction
import Mathlib.Tactic

/-! Compose the actual answer reduction into one binary-random-register
experiment and charge that experiment as a whole. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Finset DiagonalSampling Matrix Cslib.Quantum
open scoped ComplexOrder

variable {m : Fin 5 → ℕ} {s k : ℕ} {ι κ A B X Y : Type}

local notation "L" => canonicalFiveLayout m s
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s
local notation "U" => BinaryWord (Fin k)
local notation "Q" => FiveQuestion L U X Y Bits
local notation "Draw" => FiveDraw U Bits h
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The composed experiment reveals exactly the prescribed questions and
uses exactly the executable verifier's predicate on those questions. -/
theorem chargedBinaryDrawWith_exact (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (w : Seed) (a : Reply) (b : Values) :
    letI := searchedExecutableBinaryField h s modulus hv
    letI := searchedBinaryCharacteristic h s modulus hv
    letI := ZMod.algebra Bits 2
    let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hv) w
    let G := fun u => (W.circuit u).1
    (chargedBinaryDrawWith W modulus hv w a b).1 =
      (fiveAliceQuestion L (fun u => (W.left u).1) (fun u => (W.right u).1)
        q.1 q.2.1 q.2.2.1 q.2.2.2, (q.1,q.2.1),
        searchedBinaryWireVerifier G q.1 q.2.1 q.2.2.1 q.2.2.2 a b) := by
  let _ := searchedExecutableBinaryField h s modulus hv
  let _ := searchedBinaryCharacteristic h s modulus hv
  let _ := ZMod.algebra Bits 2
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hv) w
  let G := fun u => (W.circuit u).1
  have hcheck : (searchedVerifierCoreCharged (fun _ : Unit => G q.1) modulus hv ()
      q.2.1 q.2.2.1 q.2.2.2 a b).1 =
      searchedBinaryWireVerifier G q.1 q.2.1 q.2.2.1 q.2.2.2 a b := by
    rw [searchedVerifierCoreCharged_exact]
    apply Bool.eq_iff_iff.mpr
    rw [searchedBinaryWireVerifier_exact _ _ _ _ _ _ _ _ hv,
      searchedBinaryWireVerifier_exact _ _ _ _ _ _ _ _ hv]
    rfl
  change ((chargedBinaryQuestion W modulus hv q.1 q.2.1 q.2.2.1 q.2.2.2).1,
    (q.1,q.2.1), (searchedVerifierCoreCharged (fun _ : Unit => G q.1) modulus hv ()
      q.2.1 q.2.2.1 q.2.2.2 a b).1) = _
  rw [chargedBinaryQuestion_exact W modulus hv, hcheck]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Evaluate the composed binary program on the uniform random register.
Question generation uses no submitted replies: the dummy read here selects
only the two question outputs. The decision uses the actual submitted wires. -/
noncomputable def composedBinaryReject (ρ : Density) (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (M : Q → POVM Reply ι) (N : U → Pt → POVM Values κ) : ℝ :=
  avg univ fun w : Seed =>
    let obs := (chargedBinaryDrawWith W modulus hv w .dummy 0).1
    MixedBlock.prob ρ (M obs.1) (N obs.2.1.1 obs.2.1.2)
      (fun a b => ((chargedBinaryDraw W w a b).1.map (fun r => r.2.2)).getD false ≠ true)

/-- The full rejection law, including search, question generation and circuit
generation, is unchanged from the strategy-level executable theorem. -/
theorem composedBinaryReject_exact (ρ : Density) (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (M : Q → POVM Reply ι) (N : U → Pt → POVM Values κ) :
    searchedVerifierReject ρ (fun u => (W.circuit u).1) (fun u => (W.left u).1)
      (fun u => (W.right u).1) modulus hv M N = composedBinaryReject ρ W modulus hv M N := by
  let _ := searchedExecutableBinaryField h s modulus hv
  let _ := searchedBinaryCharacteristic h s modulus hv
  let _ := ZMod.algebra Bits 2
  let e := searchedBinaryLinear h s modulus hv
  let f (q : Draw) :=
    MixedBlock.prob ρ
      (M (fiveAliceQuestion L (fun u => (W.left u).1) (fun u => (W.right u).1)
        q.1 q.2.1 q.2.2.1 q.2.2.2)) (N q.1 q.2.1)
      (fun a b => ¬searchedBinaryWireVerifier (fun u => (W.circuit u).1)
        q.1 q.2.1 q.2.2.1 q.2.2.2 a b = true)
  symm
  unfold composedBinaryReject
  calc
    _ = avg univ (fun w : Seed => f (fiveSeedDrawEquiv e w)) := by
      apply congrArg (avg (univ : Finset Seed))
      funext w
      rw [chargedBinaryDrawWith_exact W modulus hv]
      simp only [chargedBinaryDraw_eq_with W modulus hv, Option.map_some, Option.getD_some,
        chargedBinaryDrawWith_exact W modulus hv]
      rfl
    _ = _ := by
      rw [scheduler_uniform_equiv]
      let j : (Fin 8 × U × Pt × Pt) ≃ Draw :=
        { toFun p := (p.2.1,p.2.2.1,p.2.2.2,p.1)
          invFun q := (q.2.2.2,q.1,q.2.1,q.2.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← scheduler_uniform_equiv j f]
      change avg univ (fun p : Fin 8 × U × Pt × Pt => f (p.2.1,p.2.2.1,p.2.2.2,p.1)) = _
      rw [scheduler_uniform_prod (fun t (p : U × Pt × Pt) => f (p.1,p.2.1,p.2.2,t))]
      have hprod (t : Fin 8) :
          avg univ (fun p : U × Pt × Pt => f (p.1,p.2.1,p.2.2,t)) =
            avg univ (fun u : U => avg univ (fun z : Pt =>
              avg univ (fun v : Pt => f (u,z,v,t)))) := by
        rw [scheduler_uniform_prod (fun u (p : Pt × Pt) => f (u,p.1,p.2,t))]
        apply congrArg (avg (univ : Finset U))
        funext u
        exact scheduler_uniform_prod (fun z v => f (u,z,v,t))
      simp only [hprod, searchedVerifierReject]
      rfl

variable [Fintype A] [Fintype B]

set_option maxHeartbeats 800000 in
-- The outcome types are nested finite binary coefficient functions.
/-- Soundness for the composed experiment, with the exact same state and
manuscript's constant. Source execution is not replaced by a semantics-only
sampler in the expression for the actual rejection probability. -/
theorem composedBinary_answer_soundness (W : BinaryDrawSource m s k X Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit L (fun u => (W.circuit u).1) accept)
    (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Q → POVM Reply ι) (N : U → Pt → POVM Values κ)
    [Finite X] [Finite Y] :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (W.left u).1) (N₀ (W.right u).1)
        (fun a b => ¬accept u a b)) ≤
        answerReductionConstant * composedBinaryReject ρ W modulus hv M N := by
  rw [← composedBinaryReject_exact]
  exact searched_answer_reduction_soundness (fun u => (W.circuit u).1)
    (fun u => (W.left u).1) (fun u => (W.right u).1) accept C a₀ b₀ modulus hv hρ hρ1 M N

end Papers.LowTotalDegree.Tuple
