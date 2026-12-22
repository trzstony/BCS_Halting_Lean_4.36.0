import NativeFreshRegister
import NativeSequentialSparseLift

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeFreshRegister
open Matrix NativeSequentialUnitaryDensity
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators

noncomputable section

variable {d T A P : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [Fintype P] [DecidableEq P]

abbrev GlobalRecord (P T A : Type*) := P → T → A
abbrev GlobalMem (P d T A : Type*) := P → d × (T → A)
abbrev GlobalData (P d : Type*) := P → d

def withRecord (r : GlobalRecord P T A) (v : GlobalData P d) : GlobalMem P d T A :=
  fun p => (v p,r p)

def dataOf (v : GlobalMem P d T A) : GlobalData P d := fun p => (v p).1
def recordOf (v : GlobalMem P d T A) : GlobalRecord P T A := fun p => (v p).2

def globalEmbed (r : GlobalRecord P T A) : Matrix (GlobalMem P d T A) (GlobalData P d) ℂ := by
  classical
  exact fun i j => if i = withRecord r j then 1 else 0

theorem globalEmbed_at {r : GlobalRecord P T A} {i : GlobalMem P d T A}
    {j : GlobalData P d} :
    i = withRecord r j ↔ dataOf i = j ∧ recordOf i = r := by
  simp only [withRecord,dataOf,recordOf,funext_iff,Prod.mk.eta,Prod.ext_iff]
  exact forall_and

theorem mul_globalEmbed (r : GlobalRecord P T A)
    (M : Matrix (GlobalMem P d T A) (GlobalMem P d T A) ℂ)
    (i : GlobalMem P d T A) (j : GlobalData P d) :
    (M * globalEmbed (d := d) r) i j = M i (withRecord r j) := by
  classical
  simp [globalEmbed, Matrix.mul_apply, mul_ite]

theorem globalEmbed_mul (r : GlobalRecord P T A)
    (K : Matrix (GlobalData P d) (GlobalData P d) ℂ)
    (i : GlobalMem P d T A) (j : GlobalData P d) :
    (globalEmbed (d := d) r * K) i j = if recordOf i = r then K (dataOf i) j else 0 := by
  classical
  by_cases h : recordOf i = r
  · simp [globalEmbed, Matrix.mul_apply, globalEmbed_at, h, ite_mul, eq_comm]
  · simp [globalEmbed, Matrix.mul_apply, globalEmbed_at, h]

def write (r : GlobalRecord P T A) (p : P) (t : T) (a : A) : GlobalRecord P T A :=
  Function.update r p (Function.update (r p) t a)

theorem recordOf_eq_write (i : GlobalMem P d T A) (r : GlobalRecord P T A) (p : P)
    (t : T) (a : A) :
    recordOf i = write r p t a ↔
      (i p).2 t = a ∧
      (∀ s : {j : T // j ≠ t}, (i p).2 s = r p s) ∧
      (∀ q, q ≠ p → (i q).2 = r q) := by
  change recordOf i = Function.update r p (Function.update (r p) t a) ↔ _
  rw [eq_update_iff, eq_update_iff]
  simp only [recordOf]
  constructor
  · rintro ⟨⟨ha,hr⟩,ho⟩
    exact ⟨ha,hr,fun q hq => ho ⟨q,hq⟩⟩
  · rintro ⟨ha,hr,ho⟩
    exact ⟨⟨ha,hr⟩,fun q => ho q q.property⟩

def localBranch (p : P) (t : T) (a : A) (U : Matrix (d × A) (d × A) ℂ) :
    Matrix (GlobalMem P d T A) (GlobalMem P d T A) ℂ :=
  sparseLift (localSelect p (fun i => decide (i.2 t = a))) (lift t U)

def localUnrefined (p : P) (K : Matrix d d ℂ) :
    Matrix (GlobalData P d) (GlobalData P d) ℂ :=
  sparseLift (localSelect p (fun _ => true)) K

/-- The same prover acts with the same fixed tensor-factor locality. The
record on every other prover and the rest of its own registers are
unaltered by this branch. -/
theorem global_fresh_branch (p : P) (t : T) (r : GlobalRecord P T A) (a₀ a : A)
    (hfresh : r p t = a₀) (U : Matrix (d × A) (d × A) ℂ) (K : Matrix d d ℂ)
    (h : ancillaProj d a * (U * ancillaEmbed d a₀) = ancillaEmbed d a * K) :
    localBranch p t a U * globalEmbed (d := d) r =
      globalEmbed (d := d) (write r p t a) * localUnrefined p K := by
  classical
  ext i j
  have hh := congrArg (fun M : Matrix (d × A) d ℂ => M ((i p).1,(i p).2 t) (j p)) h
  simp only [ancillaProj, Matrix.diagonal_mul, mul_ancillaEmbed, ancillaEmbed_mul] at hh
  simp only [localBranch,localUnrefined,mul_globalEmbed,globalEmbed_mul,localLift_apply,
    recordOf_eq_write,withRecord,dataOf,decide_eq_true_eq,true_and,lift_apply]
  have ht : (∀ q : P, q ≠ p → i q = (j q,r q)) ↔
      (∀ q : P, q ≠ p → (i q).1 = j q) ∧ (∀ q : P, q ≠ p → (i q).2 = r q) := by
    exact ⟨fun h => ⟨fun q hq => congrArg Prod.fst (h q hq),
      fun q hq => congrArg Prod.snd (h q hq)⟩,
      fun ⟨h1,h2⟩ q hq => Prod.ext (h1 q hq) (h2 q hq)⟩
  simp only [ht,hfresh]
  by_cases ha : (i p).2 t = a
  · simp only [ha, ite_true, one_mul] at hh ⊢
    rw [hh]
    split_ifs <;> simp_all only [and_true, and_false, true_and, false_and, mul_zero,
      mul_one, ite_self] <;> tauto
  · simp [ha]

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.global_fresh_branch
