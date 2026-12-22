import NativeFreshRegisterLocal
import NativeFreshRegisterCoarsen

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeFreshRegister
open Matrix
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators

noncomputable section

variable {d T A P H : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [Fintype P] [DecidableEq P]

/-- Event contains prover number, fresh *local* register, a visible-history
index, and one refined output (visible symbol plus private label). -/
abbrev LocalEvent (P T H A : Type*) := (P × T) × H × A

def localRecords (r : GlobalRecord P T A) :
    List (LocalEvent P T H A) → GlobalRecord P T A
  | [] => r
  | ((p,t),_,a)::l => write (localRecords r l) p t a

theorem localRecords_fresh (r : GlobalRecord P T A) {l : List (LocalEvent P T H A)}
    {p : P} {t : T} (hf : (p,t) ∉ l.map Prod.fst) :
    localRecords r l p t = r p t := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨⟨p',t'⟩,h,a⟩
    have ht : (p,t) ≠ (p',t') := fun ht => hf (by simp [ht])
    have hl : (p,t) ∉ l.map Prod.fst := fun hh => hf (by simp [hh])
    by_cases hp : p = p'
    · subst p'
      have hn : t ≠ t' := fun he => ht (by rw [he])
      simpa only [localRecords,write,Function.update_self,Function.update_of_ne hn] using ih hl
    · simpa only [localRecords,write,Function.update_of_ne hp] using ih hl

def localOldPath (K : H → A → Matrix d d ℂ) :
    List (LocalEvent P T H A) → Matrix (GlobalData P d) (GlobalData P d) ℂ
  | [] => 1
  | ((p,_),h,a)::l => localUnrefined p (K h a) * localOldPath K l

def localNewPath (U : H → Matrix (d × A) (d × A) ℂ) :
    List (LocalEvent P T H A) → Matrix (GlobalMem P d T A) (GlobalMem P d T A) ℂ
  | [] => 1
  | ((p,t),h,a)::l => localBranch p t a (U h) * localNewPath U l

theorem localPath_branch (a₀ : A) (K : H → A → Matrix d d ℂ)
    (U : H → Matrix (d × A) (d × A) ℂ)
    (hU : ∀ h a, ancillaProj d a * (U h * ancillaEmbed d a₀) =
      ancillaEmbed d a * K h a)
    (l : List (LocalEvent P T H A)) (hfresh : (l.map Prod.fst).Nodup) :
    localNewPath U l * globalEmbed (d := d) (fun _ : P => fun _ : T => a₀) =
      globalEmbed (localRecords (fun _ : P => fun _ : T => a₀) l) * localOldPath K l := by
  induction l with
  | nil => simp [localNewPath, localOldPath, localRecords]
  | cons e l ih =>
    rcases e with ⟨⟨p,t⟩,h,a⟩
    have hh := List.nodup_cons.mp hfresh
    simp only [localNewPath, localOldPath, localRecords]
    rw [Matrix.mul_assoc, ih hh.2, ← Matrix.mul_assoc]
    rw [global_fresh_branch p t _ a₀ a (localRecords_fresh _ hh.1) _ _ (hU h a),
      Matrix.mul_assoc]

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.localPath_branch
