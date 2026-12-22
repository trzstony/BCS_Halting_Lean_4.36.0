import MIPRE.Foundations.ValueApprox.Strategy
import MIPRE.Foundations.GameDescription

/-! A fair-coin one-round verifier is evaluated with one fixed strategy,
averaged over the private seeds. The players see tagged questions only;
the acceptance test may still depend on the hidden seed. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeMIPFairGame

open HaltingGameValue (GameData)
open MIPRE MIPRE.ValueApprox
open WithLp Matrix
open scoped BigOperators
noncomputable section

abbrev Branch := ℕ × ℕ × List (ℕ × ℕ)
abbrev FairData := ℕ × ℕ × List Branch

def xTag (x : ℕ) := 2*x
def yTag (y : ℕ) := 2*y+1
def nX (d : FairData) := 2*d.1+1
def nA (d : FairData) := d.2.1
def seeds (d : FairData) := d.2.2

abbrev branchGameData (d : FairData) (b : Branch) : GameData :=
  ⟨nX d,nA d,[(xTag b.1,yTag b.2.1,1)],
    b.2.2.map fun p => (xTag b.1,yTag b.2.1,p.1,p.2)⟩

abbrev base (d : FairData) : GameData := ⟨nX d,nA d,[],[]⟩

abbrev S (d : FairData) := TensorProductStrategy (base d).game
abbrev E (d : FairData) :=
  ExactStrategy (Fin (nX d+1)) (Fin (nX d+1)) (Fin (nA d+1)) (Fin (nA d+1))

/-- The same projectors and state are used on every seed. -/
def onGame (d : FairData) (b : Branch) (s : S d) :
    TensorProductStrategy (branchGameData d b).game where
  dA := s.dA
  dB := s.dB
  ψ := s.ψ
  ψ_unit := s.ψ_unit
  PA := s.PA
  PB := s.PB

def score (d : FairData) (s : S d) : ℝ :=
  ((seeds d).map fun b => (onGame d b s).value).sum / (seeds d).length

def exactScore (d : FairData) (s : E d) : ℝ :=
  ((seeds d).map fun b => s.value (branchGameData d b).game).sum / (seeds d).length

def value (d : FairData) : ℝ := ⨆ s : S d, score d s

private theorem sum_le_length (l : List ℝ) (h : ∀ a ∈ l, a ≤ 1) :
    l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [add_comm (1 : ℝ)] using add_le_add h1 h2

theorem score_le_one (d : FairData) (s : S d) : score d s ≤ 1 := by
  unfold score
  by_cases h : (seeds d).length = 0
  · simp [h]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h),one_mul]
  simpa using sum_le_length ((seeds d).map fun b => (onGame d b s).value) (by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact (onGame d b s).value_le_one)

theorem score_bdd (d : FairData) : BddAbove (Set.range (score d)) :=
  ⟨1, by rintro _ ⟨s,rfl⟩; exact score_le_one d s⟩

theorem exactScore_toStrategy (d : FairData) (c : E d) (hc : c.IsValid) :
    exactScore d c = score d (c.toStrategy (base d).game hc) := by
  unfold exactScore score
  apply congrArg (fun z : ℝ => z / (seeds d).length)
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  let G := (branchGameData d b).game
  let c' : ExactStrategy (Fin ((branchGameData d b).nX+1)) (Fin ((branchGameData d b).nX+1))
    (Fin ((branchGameData d b).nA+1)) (Fin ((branchGameData d b).nA+1)) := c
  exact (ExactStrategy.value_toStrategy c' G (show c'.IsValid from hc)).symm


end
end HaltingLCS.NativeMIPFairGame
