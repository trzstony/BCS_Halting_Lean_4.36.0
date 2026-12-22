import NativeKernelBitNames

/-! Point-major, then mask-major bit-slot order. The proof/bit link
adds a same-width list of identical input names; no occurrence is lost. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
namespace HaltingLCS.NativeKernelBitSlots

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeKernelBitNames
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode

abbrev Input := (ℕ × ℕ) × (List PointWords × List (List Bool))
def encInput : Input ↪ List Bool :=
  encPair (encPair encNat encUnary) (encPair (encList pointWordsEncoding) (encList encBits))
abbrev AtPoint := Input × PointWords
def encAtPoint : AtPoint ↪ List Bool := encPair encInput pointWordsEncoding

def atPoint (x : AtPoint) : List ℕ :=
  x.1.2.2.map fun b => proof (x.1.1,x.2,b)

theorem atPoint_polytime : ComputableInPolyTime atPoint encAtPoint (encList encNat) := by
  have h : ComputableInPolyTime (id : AtPoint → AtPoint) encAtPoint encAtPoint := id'
  let hx := fst encAtPoint encBits
  have hn := h.fst'.fst'.comp hx
  have hz := h.snd'.comp hx
  exact mapWithInput h.fst'.snd'.snd'
    (proof_polytime.comp (hn.prod (hz.prod (snd encAtPoint encBits))))

def proofSlots (x : Input) : List ℕ :=
  x.2.1.flatMap fun y => atPoint (x,y)

theorem proofSlots_polytime : ComputableInPolyTime proofSlots encInput (encList encNat) := by
  exact flatMapWithInput (snd (encPair encNat encUnary)
    (encPair (encList pointWordsEncoding) (encList encBits))).fst' atPoint_polytime

def linkSlots (x : Input × ℕ) : List ℕ :=
  let names := proofSlots x.1
  names ++ List.replicate names.length x.2

theorem linkSlots_polytime :
    ComputableInPolyTime linkSlots (encPair encInput encNat) (encList encNat) := by
  have hx := proofSlots_polytime.comp (fst encInput encNat)
  have hn := (length_list encNat).comp hx
  exact listAppend' hx (replicate hn (snd encInput encNat))

theorem proofSlots_length (x : Input) :
    (proofSlots x).length = x.2.1.length * x.2.2.length := by
  obtain ⟨p,ys,bs⟩ := x
  unfold proofSlots at *
  induction ys with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    simp only [atPoint, List.length_map] at ih ⊢
    rw [ih]
    simp only [Nat.succ_mul]
    omega

theorem linkSlots_length (x : Input × ℕ) :
    (linkSlots x).length = 2 * x.1.2.1.length * x.1.2.2.length := by
  rw [linkSlots, List.length_append, List.length_replicate, proofSlots_length]
  ring

theorem linkSlots_suffix (x : Input × ℕ) :
    (linkSlots x).drop (proofSlots x.1).length =
      List.replicate (proofSlots x.1).length x.2 := by
  simp [linkSlots]

end HaltingLCS.NativeKernelBitSlots

#print axioms HaltingLCS.NativeKernelBitSlots.proofSlots_polytime
#print axioms HaltingLCS.NativeKernelBitSlots.linkSlots_polytime
#print axioms HaltingLCS.NativeKernelBitSlots.linkSlots_suffix
