import NativeNestedKernelInput

/-! Keep outer input names and inner proof names disjoint by using a
fixed-size arithmetic block per outer test. Equality of first-layer
names is retained, even when they occur at several input slots. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace HaltingLCS.NativeNestedKernelNames
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Prefix := (ℕ × ℕ) × (ℕ × List ℕ)
abbrev Input := Prefix × ℕ
def encPrefix : Prefix ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat (encList encNat))
def encInput : Input ↪ List Bool := encPair encPrefix encUnary

def auxiliary (global block key pos : ℕ) : ℕ :=
  global + (pos + block * key)

def wired (x : Input) : ℕ :=
  if x.2 < x.1.2.2.length then x.1.2.2.getD x.2 0
  else auxiliary x.1.1.1 x.1.1.2 x.1.2.1 (x.2 - x.1.2.2.length)

theorem wired_polytime : ComputableInPolyTime wired encInput encNat := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hs := h.fst'.snd'.snd'
  have hn := unary_to_binary.comp ((length_list encNat).comp hs)
  have hi := unary_to_binary.comp h.snd'
  have hp := listGetDWithInput hs h.snd' 0
  unfold wired auxiliary
  simpa only [Function.comp_def, id_eq, decide_eq_true_eq] using (binary_lt' hi hn).ite hp
    (binary_add' h.fst'.fst'.fst'
      (binary_add' (binary_sub' hi hn) (binary_mul' h.fst'.fst'.snd' h.fst'.snd'.fst')))

theorem wired_input (global block key : ℕ) (slots : List ℕ) (i : Fin slots.length) :
    wired (((global,block),(key,slots)),i.val) = slots.get i := by
  simp [wired, i.isLt]

theorem wired_proof (global block key : ℕ) (slots : List ℕ) (pos : ℕ) :
    wired (((global,block),(key,slots)),slots.length+pos) = auxiliary global block key pos := by
  have h : ¬slots.length + pos < slots.length := by omega
  simp [wired, h]

theorem auxiliary_disjoint (global block key pos idx : ℕ) (hi : idx < global) :
    idx ≠ auxiliary global block key pos := by
  unfold auxiliary
  omega

theorem auxiliary_injective {global block k j p q : ℕ} (hp : p < block) (hq : q < block)
    (h : auxiliary global block k p = auxiliary global block j q) : k = j ∧ p = q := by
  have h' : p + block * k = q + block * j := Nat.add_left_cancel h
  have hr := congrArg (· % block) h'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hr
  subst q
  have hh : block * k = block * j := Nat.add_left_cancel h'
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) hh,rfl⟩

theorem auxiliary_bound {global block key pos total : ℕ}
    (hp : pos < block) (hk : key < total) :
    auxiliary global block key pos < global + block * total := by
  unfold auxiliary
  have h : block * (key+1) ≤ block * total := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h
  omega

end HaltingLCS.NativeNestedKernelNames

#print axioms HaltingLCS.NativeNestedKernelNames.wired_polytime
#print axioms HaltingLCS.NativeNestedKernelNames.wired_input
#print axioms HaltingLCS.NativeNestedKernelNames.wired_proof
#print axioms HaltingLCS.NativeNestedKernelNames.auxiliary_injective
