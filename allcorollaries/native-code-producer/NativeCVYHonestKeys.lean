import NativeCVYHonestQuestion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 460000
set_option maxRecDepth 2000

namespace HaltingLCS.NativeCVYHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYHonestAnswers
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (encOuter)
open NativeKernelPaddedInterpolation (Word Words encWords)

open HaltingLCS.NativeCVYDrawOccurrences (Occurrence encOccurrence)

def keyTag (key : Key) : Bool × ℕ :=
  key.elim (fun a => (false,2 * aliceID a)) (fun b => (true,bobID b))

def encKeyTag : (Bool × ℕ) ↪ List Bool := encPair encBool encNat
theorem keyTag_polytime : ComputableInPolyTime keyTag encKey encKeyTag := by
  exact sumElim (encA := encAliceKey) (encB := encBobKey)
    ((const false).prod (binary_mul' (const 2) aliceID_polytime))
    ((const true).prod bobID_polytime)

theorem keyTag_injective : Function.Injective keyTag := by
  intro a b h
  cases a <;> cases b
  · apply congrArg Sum.inl
    apply aliceID_injective
    have hh := congrArg Prod.snd h
    change 2 * aliceID _ = 2 * aliceID _ at hh
    omega
  · have hn := congrArg Prod.fst h
    change false = true at hn
    cases hn
  · have hn := congrArg Prod.fst h
    change true = false at hn
    cases hn
  · exact congrArg Sum.inr (bobID_injective (congrArg Prod.snd h))

def distinctKeys (qs : List Key) : List Key := qs.eraseDupsBy fun a b => decide (keyTag a = keyTag b)

theorem distinctKeys_polytime :
    ComputableInPolyTime distinctKeys (encList encKey) (encList encKey) := by
  let e := encPair (encList encKey) encKey
  have L := keyTag_polytime.comp (fst e encKey).snd'
  have R := keyTag_polytime.comp (snd e encKey)
  exact eraseDupsByWithInput id' (decide_eq' L R)

theorem distinctKeys_mem (qs : List Key) (k : Key) : k ∈ distinctKeys qs ↔ k ∈ qs := by
  classical
  have h : (fun a b : Key => decide (keyTag a = keyTag b)) = fun a b => decide (a=b) := by
    funext a b
    by_cases hab : a = b
    · subst b
      simp
    · have htag : keyTag a ≠ keyTag b := fun he => hab (keyTag_injective he)
      simp [hab,htag]
  rw [distinctKeys,h]
  exact List.mem_eraseDupsBy_eq

theorem distinctKeys_nodup (qs : List Key) : (distinctKeys qs).Nodup := by
  classical
  have h : (fun a b : Key => decide (keyTag a = keyTag b)) = fun a b => decide (a=b) := by
    funext a b
    by_cases hab : a = b
    · subst b
      simp
    · have htag : keyTag a ≠ keyTag b := fun he => hab (keyTag_injective he)
      simp [hab,htag]
  rw [distinctKeys,h]
  exact List.nodup_eraseDupsBy_eq _

def drawKeys (p : Geom × Occurrence) : List Key :=
  let e := expose (p.1,p.2.1)
  [.inl e.1.1,.inr e.1.2]

theorem drawKeys_polytime :
    ComputableInPolyTime drawKeys (encPair encGeom encOccurrence) (encList encKey) := by
  let e := expose_polytime.comp ((fst encGeom encOccurrence).prod (snd encGeom encOccurrence).fst')
  exact ((sumInl encAliceKey encBobKey).comp e.fst'.fst').cons'
    (((sumInr encAliceKey encBobKey).comp e.fst'.snd').cons' (const []))

abbrev Draws := Geom × List Occurrence
def encDraws : Draws ↪ List Bool := encPair encGeom (encList encOccurrence)

def keys (p : Draws) : List Key :=
  distinctKeys (p.2.flatMap fun d => drawKeys (p.1,d))

theorem keys_polytime : ComputableInPolyTime keys encDraws (encList encKey) := by
  let z := (fst encGeom (encList encOccurrence)).comp (fst encDraws encOccurrence)
  exact distinctKeys_polytime.comp
    (flatMapWithInput (snd encGeom (encList encOccurrence)) (drawKeys_polytime.comp (z.prod (snd encDraws encOccurrence))))

theorem keys_mem (p : Draws) (k : Key) :
    k ∈ keys p ↔ ∃ d ∈ p.2, k ∈ drawKeys (p.1,d) := by
  simp only [keys,distinctKeys_mem,List.mem_flatMap]

end HaltingLCS.NativeCVYHonestCatalogue

#print axioms HaltingLCS.NativeCVYHonestCatalogue.keys_polytime
#print axioms HaltingLCS.NativeCVYHonestCatalogue.keys_mem
#print axioms HaltingLCS.NativeCVYHonestCatalogue.distinctKeys_nodup
