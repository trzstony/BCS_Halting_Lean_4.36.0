import NativeNestedKernelNames

/-! Dense namespace alternative: a prefix sum of the *actual* auxiliary
sizes removes the need for unused names in the CVY bit tester.
The prefix computation uses the already checked binary-list sum. -/
set_option autoImplicit false
set_option maxHeartbeats 320000

namespace HaltingLCS.NativeNestedDenseNames
open Turing.MultiTapeTM ComputableInPolyTime

def offset (widths : List ℕ) (k : ℕ) : ℕ := (widths.take k).sum

theorem offset_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => offset x.1 x.2)
      (encPair (encList encNat) encUnary) encNat := by
  exact binary_sum.comp (takeUnary encNat)

theorem offset_succ (widths : List ℕ) (i : ℕ) (hi : i < widths.length) :
    offset widths (i+1) = offset widths i + widths[i] := by
  unfold offset
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

theorem offset_mono (widths : List ℕ) : Monotone (offset widths) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < widths.length
  · rw [offset_succ widths i hi]
    exact Nat.le_add_right .. 
  · have h : widths.length ≤ i := by omega
    simp [offset, List.take_of_length_le h, List.take_of_length_le (h.trans (Nat.le_succ _))]

abbrev Visible := (List ℕ × ℕ) × (ℕ × List ℕ)
abbrev Input := Visible × ℕ
def encVisible : Visible ↪ List Bool :=
  encPair (encPair (encList encNat) encNat) (encPair encUnary (encList encNat))
def encInput : Input ↪ List Bool := encPair encVisible encUnary

def wired (x : Input) : ℕ :=
  let ((widths,n),(k,slots)) := x.1
  if x.2 < slots.length then slots.getD x.2 0
  else n + (offset widths k + (x.2 - slots.length))

theorem wired_polytime : ComputableInPolyTime wired encInput encNat := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hs := h.fst'.snd'.snd'
  have hn := unary_to_binary.comp ((length_list encNat).comp hs)
  have hi := unary_to_binary.comp h.snd'
  have hp := listGetDWithInput hs h.snd' 0
  have ho := offset_polytime.comp (h.fst'.fst'.fst'.prod h.fst'.snd'.fst')
  unfold wired
  simpa only [Function.comp_def,id_eq,decide_eq_true_eq] using
    (binary_lt' hi hn).ite hp (binary_add' h.fst'.fst'.snd' (binary_add' ho (binary_sub' hi hn)))

theorem wired_input (widths slots : List ℕ) (n k : ℕ) (i : Fin slots.length) :
    wired (((widths,n),(k,slots)),i.val) = slots.get i := by
  simp [wired,i.isLt]

theorem wired_proof (widths slots : List ℕ) (n k v : ℕ) :
    wired (((widths,n),(k,slots)),slots.length + v) = n + (offset widths k + v) := by
  have h : ¬slots.length+v < slots.length := by omega
  simp [wired,h]

theorem indexed_disjoint (widths : List ℕ) (n : ℕ) (i j : Fin widths.length)
    (p q : ℕ) (hp : p < widths.get i) (hq : q < widths.get j)
    (h : n + (offset widths i.val + p) = n + (offset widths j.val + q)) :
    i = j ∧ p = q := by
  have h₁ (hab : i.val < j.val) : False := by
    have hum := offset_mono widths (show i.val+1 ≤ j.val from hab)
    rw [offset_succ widths i.val i.isLt] at hum
    change p < widths[i.val] at hp
    omega
  have h₂ (hab : j.val < i.val) : False := by
    have hum := offset_mono widths (show j.val+1 ≤ i.val from hab)
    rw [offset_succ widths j.val j.isLt] at hum
    change q < widths[j.val] at hq
    omega
  have hij := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
  have he := Fin.ext hij
  subst j
  exact ⟨rfl,by omega⟩

theorem indexed_bound (widths : List ℕ) (n : ℕ) (i : Fin widths.length)
    (p : ℕ) (hp : p < widths.get i) :
    n + (offset widths i.val + p) < n + widths.sum := by
  have h := offset_mono widths (show i.val+1 ≤ widths.length from i.isLt)
  rw [offset_succ widths i.val i.isLt] at h
  change p < widths[i.val] at hp
  have hf : offset widths widths.length = widths.sum := by simp [offset]
  rw [hf] at h
  omega

end HaltingLCS.NativeNestedDenseNames

#print axioms HaltingLCS.NativeNestedDenseNames.wired_polytime
#print axioms HaltingLCS.NativeNestedDenseNames.indexed_disjoint
#print axioms HaltingLCS.NativeNestedDenseNames.indexed_bound
