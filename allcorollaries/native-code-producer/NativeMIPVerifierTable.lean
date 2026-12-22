import NativeMIPVerifierCode
import NativeMIPFairGame

set_option autoImplicit false
set_option maxHeartbeats 260000
namespace HaltingLCS.NativeMIPFairGame
open NativeMIPVerifierCode
open Turing.MultiTapeTM
noncomputable section
def answerCount (V : Verifier) (x : Input) := 2 ^ V.answerBits x
def questionCount (V : Verifier) (x : Input) := 2 ^ V.questionBits x
def seedCount (V : Verifier) (x : Input) := 2 ^ V.seedBits x

def answerPair (V : Verifier) (z : SeedInput) (j : ℕ) : Answers :=
  (j / answerCount V z.1,j % answerCount V z.1)

def accepted (V : Verifier) (z : SeedInput) : List Answers :=
  (((List.range (answerCount V z.1 * answerCount V z.1)).map fun j =>
    (answerPair V z j,V.accept (z,answerPair V z j))).filter Prod.snd).map Prod.fst

def branch (V : Verifier) (z : SeedInput) : Branch :=
  (V.alice z,V.bob z,accepted V z)

def data (V : Verifier) (x : Input) : FairData :=
  (questionCount V x - 1, answerCount V x - 1,
    (List.range (seedCount V x)).map fun j => branch V (x,j))

theorem seeds_data_ne_nil (V : Verifier) (x : Input) : seeds (data V x) ≠ [] := by
  unfold seeds data
  simp [seedCount]

theorem accepted_mem_iff (V : Verifier) (z : SeedInput) (a b : ℕ)
    (ha : a < answerCount V z.1) (hb : b < answerCount V z.1) :
    (a,b) ∈ accepted V z ↔ V.accept (z,(a,b)) = true := by
  constructor
  · intro h
    unfold accepted at h
    obtain ⟨p,hp,hpeq⟩ := List.mem_map.mp h
    have hp' := List.mem_filter.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp'.1
    rw [← hpeq]
    exact hp'.2
  · intro h
    let k := answerCount V z.1
    have hk : 0 < k := by unfold k answerCount; positivity
    have hj : k*a+b < k*k := by
      calc
        k*a+b < k*a+k := Nat.add_lt_add_left hb _
        _ = k*(a+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ ≤ k*k := Nat.mul_le_mul_left _ (by omega)
    have hd : answerPair V z (k*a+b) = (a,b) := by
      change ((k*a+b)/k,(k*a+b)%k) = (a,b)
      rw [Nat.mul_add_div hk,Nat.div_eq_of_lt hb,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
    unfold accepted
    apply List.mem_map.mpr
    refine ⟨(answerPair V z (k*a+b),V.accept (z,answerPair V z (k*a+b))),?_,hd⟩
    exact List.mem_filter.mpr
      ⟨List.mem_map_of_mem (List.mem_range.mpr hj),by simp [hd,h]⟩

theorem branch_valid (V : Verifier) (x : Input) (j : ℕ) (hj : j < seedCount V x) :
    xTag (branch V (x,j)).1 < nX (data V x)+1 ∧
      yTag (branch V (x,j)).2.1 < nX (data V x)+1 := by
  have ha := V.alice_lt x j hj
  have hb := V.bob_lt x j hj
  have hq : 0 < 2 ^ V.questionBits x := by positivity
  simp only [branch,xTag,yTag,nX,data,questionCount]
  omega


end
end HaltingLCS.NativeMIPFairGame
