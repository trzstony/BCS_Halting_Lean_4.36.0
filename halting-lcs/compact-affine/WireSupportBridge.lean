import CompactAffineTransport
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Exact finite maps between the numeric mask alphabet and field-valued
masks, and between tuples of incidence slots and supported repeated
question pairs. These maps do not assume distinct contents across rows. -/

namespace HaltingLCS.WireSupportBridge

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CompactAffineTransport

def wireBits (k m : ℕ) (i : Fin k) : ZMod 2 := BaseAffineData.ofBool (m.testBit i.val)

def maskBits (k : ℕ) (m : Fin (2 ^ k)) : Fin k → ZMod 2 := wireBits k m.val

theorem maskBits_injective (k : ℕ) : Function.Injective (maskBits k) := by
  intro m n h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact BaseAffineData.ofBool_inj (congrFun h ⟨i, hi⟩)
  · have hk : k ≤ i := Nat.le_of_not_lt hi
    have hm : m.val < 2 ^ i := m.isLt.trans_le (Nat.pow_le_pow_right (by decide) hk)
    have hn : n.val < 2 ^ i := n.isLt.trans_le (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.testBit_lt_two_pow hm, Nat.testBit_lt_two_pow hn]

/-- A uniform numeric mask is exactly one uniform field mask. -/
noncomputable def maskEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  Equiv.ofBijective (maskBits k) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨maskBits_injective k, by simp [ZMod.card]⟩

private theorem ofBool_xor (a b : Bool) :
    BaseAffineData.ofBool (a ^^ b) = BaseAffineData.ofBool a + BaseAffineData.ofBool b := by
  cases a <;> cases b <;> decide

theorem wireBits_xor (k h q : ℕ) (i : Fin k) :
    wireBits k (h.xor q) i = wireBits k h i + wireBits k q i := by
  simp only [wireBits, show h.xor q = h ^^^ q from rfl, Nat.testBit_xor, ofBool_xor]

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

/-- The supported pairs in the compact repeated game. Alice's coordinate
remains its original row occurrence index. -/
def SupportedPairs (D : BaseGame.Layout X V) (k : ℕ) :=
  {q : (Fin k → X) × (Fin k → V) // ∀ i, q.2 i ∈ D.support (q.1 i)}

def incidencePair (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3) (k : ℕ)
    (z : (Fin k → X) × (Fin k → Fin 3)) : SupportedPairs D k :=
  ⟨(z.1, fun i => slot D h₃ (z.1 i) (z.2 i)), fun i => slot_mem D h₃ (z.1 i) (z.2 i)⟩

/-- One occurrence/slot tuple corresponds to exactly one supported
question pair and vice versa. -/
noncomputable def incidenceEquiv (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)
    (k : ℕ) : ((Fin k → X) × (Fin k → Fin 3)) ≃ SupportedPairs D k := by
  classical
  refine Equiv.ofBijective (incidencePair D h₃ k) ⟨?_, ?_⟩
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    have hx : x = y := congrArg (fun p => p.val.1) h
    subst y
    refine Prod.ext rfl (funext fun i => (slot D h₃ (x i)).injective ?_)
    exact congrArg (fun p => p.val.2 i) h
  · rintro ⟨⟨x, y⟩, h⟩
    choose s hs using fun i => (unique_slot_of_supported D h₃ (x i) (h i)).exists
    exact ⟨(x, s), Subtype.ext (Prod.ext rfl (funext hs))⟩

end HaltingLCS.WireSupportBridge

#print axioms HaltingLCS.WireSupportBridge.maskEquiv
#print axioms HaltingLCS.WireSupportBridge.wireBits_xor
#print axioms HaltingLCS.WireSupportBridge.incidenceEquiv
