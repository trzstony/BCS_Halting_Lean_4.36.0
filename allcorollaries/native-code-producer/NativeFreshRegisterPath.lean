import NativeFreshRegister

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 350000
namespace HaltingLCS.NativeFreshRegister

open Matrix
open scoped BigOperators
open Papers.LowTotalDegree.BCSHalting.VidickDilation

noncomputable section

variable {d T A H : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

/-- A single step records its fresh register, current local history index,
and one refined output. Paths are in reverse chronological order. -/
abbrev Event (T H A : Type*) := T × H × A

def recordAt (r : T → A) : List (Event T H A) → T → A
  | [] => r
  | (t,_,a)::p => Function.update (recordAt r p) t a

theorem recordAt_eq_of_fresh (r : T → A) {l : List (Event T H A)} {t : T}
    (h : t ∉ l.map Prod.fst) : recordAt r l t = r t := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ht : t ≠ e.1 := fun ht => h (by simp [ht])
    have hl : t ∉ l.map Prod.fst := fun hh => h (by simp [hh])
    simpa only [recordAt, Function.update_of_ne ht] using ih hl

def oldPath (K : H → A → Matrix d d ℂ) : List (Event T H A) → Matrix d d ℂ
  | [] => 1
  | (_,h,a)::p => K h a * oldPath K p

def refinedPath (U : H → Matrix (d × A) (d × A) ℂ) :
    List (Event T H A) → Matrix (d × (T → A)) (d × (T → A)) ℂ
  | [] => 1
  | (t,h,a)::p => (recordProj (d := d) t a * lift t (U h)) * refinedPath U p

theorem refinedPath_branch (a₀ : A) (K : H → A → Matrix d d ℂ)
    (U : H → Matrix (d × A) (d × A) ℂ)
    (hU : ∀ h a, ancillaProj d a * (U h * ancillaEmbed d a₀) =
      ancillaEmbed d a * K h a)
    (l : List (Event T H A)) (hfresh : (l.map Prod.fst).Nodup) :
    refinedPath U l * recordEmbed (d := d) (fun _ : T => a₀) =
      recordEmbed (recordAt (fun _ : T => a₀) l) * oldPath K l := by
  induction l with
  | nil => simp [refinedPath,oldPath,recordAt]
  | cons e l ih =>
    rcases e with ⟨t,h,a⟩
    have he := List.nodup_cons.mp hfresh
    simp only [refinedPath,oldPath,recordAt]
    rw [Matrix.mul_assoc, ih he.2, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (recordProj t a), fresh_branch
      (hfresh := recordAt_eq_of_fresh (fun _ : T => a₀) he.1)
      (h := hU h a),Matrix.mul_assoc]

def energy {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

theorem embedVector (r : T → A) (v : d → ℂ) (i : d × (T → A)) :
    (recordEmbed (d := d) r *ᵥ v) i = if i.2 = r then v i.1 else 0 := by
  classical
  rcases i with ⟨i,w⟩
  by_cases h : w = r
  · simp [recordEmbed,ancillaEmbed,Matrix.mulVec,dotProduct,Prod.mk.injEq,h,ite_mul]
  · simp [recordEmbed,ancillaEmbed,Matrix.mulVec,dotProduct,Prod.mk.injEq,h]

theorem embedEnergy (r : T → A) (v : d → ℂ) :
    energy (recordEmbed (d := d) r *ᵥ v) = energy v := by
  classical
  simp [energy,Fintype.sum_prod_type,embedVector,apply_ite Complex.normSq]

theorem refinedPath_probability (a₀ : A) (K : H → A → Matrix d d ℂ)
    (U : H → Matrix (d × A) (d × A) ℂ)
    (hU : ∀ h a, ancillaProj d a * (U h * ancillaEmbed d a₀) =
      ancillaEmbed d a * K h a)
    (l : List (Event T H A)) (hfresh : (l.map Prod.fst).Nodup) (v : d → ℂ) :
    energy (refinedPath U l *ᵥ (recordEmbed (d := d) (fun _ : T => a₀) *ᵥ v)) =
      energy (oldPath K l *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,refinedPath_branch a₀ K U hU l hfresh,
    ← Matrix.mulVec_mulVec,embedEnergy]

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.refinedPath_probability
