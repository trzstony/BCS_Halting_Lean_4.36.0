import NativeKernelNestedViews
import NativeKernelFourierBudget

/-! Sum the two comparison samplers with equal weights. The short-list
questions occupy precisely the odd Alice names; CVY uses even names.
The same Bob name function is used in both branches. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 12000
namespace HaltingLCS.NativeKernelPacketTable

open Turing.MultiTapeTM ComputableInPolyTime
open NativeLegalViewPackets NativeCodeFourierTickets
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac value)
open NativeKernelNestedViews
open NativeKernelViews (Context encContext)

abbrev Masses := List Fraction
def encMasses : Masses ↪ List Bool := encList encFrac
abbrev Input := (ℕ × List (List Bool)) × Masses
def encInput : Input ↪ List Bool := encPair (encPair encUnary NativeBinarySelection.eRows) encMasses

attribute [local irreducible] NativeKernelFourierBudget.budget NativeKernelViews.table
  denseNameCount shortTable

private def withParameter (f : ℕ → ℕ) (x : Input) : Context × List Fraction :=
  ((f x.1.1,x.1),x.2)

private theorem withParameter_polytime {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (withParameter f) encInput (encPair encContext encMasses) := by
  let p := fst (encPair encUnary NativeBinarySelection.eRows) encMasses
  let μ := snd (encPair encUnary NativeBinarySelection.eRows) encMasses
  change ComputableInPolyTime (fun x : Input => ((f x.1.1,x.1),x.2))
    (encPair (encPair encUnary NativeBinarySelection.eRows) encMasses)
    (encPair (encPair encUnary (encPair encUnary NativeBinarySelection.eRows)) encMasses)
  exact ((hf.comp p.fst').prod p).prod μ

def viewsInput : Input → Context × List Fraction :=
  withParameter NativeKernelFourierBudget.budget

theorem viewsInput_polytime :
    ComputableInPolyTime viewsInput encInput (encPair encContext encMasses) :=
  withParameter_polytime NativeKernelFourierBudget.budget_polytime

def outer (x : Input) : Outer :=
  (x.1.1,NativeKernelViews.table (viewsInput x))

attribute [local irreducible] viewsInput

theorem outer_polytime : ComputableInPolyTime outer encInput encOuter := by
  unfold outer
  exact (fst (encPair encUnary NativeBinarySelection.eRows) encMasses).fst'.prod
    (NativeKernelViews.table_polytime.comp viewsInput_polytime)

def massInputs (x : Input × List CoefficientView) : NativeViewSlotLaw.Input :=
  (NativeKernelDraws.weightedNames x.1.2,
    x.2.map fun v => (v.2.2.1,v.2.2.2.2))

theorem massInputs_polytime :
    ComputableInPolyTime massInputs (encPair encInput (encList encCoefficientView))
      NativeViewSlotLaw.encInput := by
  let a := fst encInput (encList encCoefficientView)
  let b := snd encInput (encList encCoefficientView)
  have h : ComputableInPolyTime (id : CoefficientView → CoefficientView)
      encCoefficientView encCoefficientView := id'
  have v := h.snd'.snd'
  exact (NativeKernelDraws.weightedNames_polytime.comp a.snd').prod
    ((ComputableInPolyTime.map (v.fst'.prod v.snd'.snd')).comp b)

def cvyMasses (x : Input × List CoefficientView) : List NativeViewSlotLaw.BitTicket :=
  NativeViewSlotLaw.mixture (massInputs x)

theorem cvyMasses_polytime :
    ComputableInPolyTime cvyMasses (encPair encInput (encList encCoefficientView))
      (encList NativeViewSlotLaw.encBitTicket) :=
  NativeViewSlotLaw.mixture_polytime.comp massInputs_polytime

def questionView (bobName : ℕ → ℕ) (v : CoefficientView) : CoefficientView :=
  (v.1, 2*v.2.1+1, v.2.2.1.map bobName, v.2.2.2)

theorem questionView_polytime {bobName : ℕ → ℕ}
    (hb : ComputableInPolyTime bobName encNat encNat) :
    ComputableInPolyTime (questionView bobName) encCoefficientView encCoefficientView := by
  have h : ComputableInPolyTime (id : CoefficientView → CoefficientView)
      encCoefficientView encCoefficientView := id'
  exact h.fst'.prod ((binary_add' (binary_mul' (const 2) h.snd'.fst') (const 1)).prod
    (((ComputableInPolyTime.map hb).comp h.snd'.snd'.fst').prod h.snd'.snd'.snd'))

def shortPackets (bobName : ℕ → ℕ) (vs : List CoefficientView) : List Packet :=
  vs.flatMap (makeViewPackets ∘ questionView bobName)

theorem shortPackets_polytime {bobName : ℕ → ℕ}
    (hb : ComputableInPolyTime bobName encNat encNat) :
    ComputableInPolyTime (shortPackets bobName) (encList encCoefficientView) (encList encPacket) := by
  exact flatMapWithInput id' ((makeViewPackets_polytime.comp (questionView_polytime hb)).comp
    (snd (encList encCoefficientView) encCoefficientView))

def halfCVY (p : Packet) : Packet :=
  ((2*p.1.1,p.1.2),p.2.1,p.2.2.1,p.2.2.2.1,2*p.2.2.2.2)

theorem halfCVY_polytime : ComputableInPolyTime halfCVY encPacket encPacket := by
  have p : ComputableInPolyTime (id : Packet → Packet) encPacket encPacket := id'
  have mass := p.snd'.snd'.snd'
  exact ((binary_mul' (const 2) p.fst'.fst').prod p.fst'.snd').prod
    (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod (mass.fst'.prod (binary_mul' (const 2) mass.snd'))))

theorem halfCVY_mass (p : Packet) : value (halfCVY p).2.2.2 = value p.2.2.2 / 2 := by
  simp only [halfCVY,value,Nat.cast_mul,Nat.cast_ofNat,div_div]
  rw [mul_comm]

theorem alice_branches_disjoint (v : CoefficientView) (p : Packet) (b : ℕ → ℕ) :
    (questionView b v).2.1 ≠ (halfCVY p).1.1 := by
  change 2*v.2.1 + 1 ≠ 2*p.1.1
  omega

abbrev CVYInput := ℕ × List NativeViewSlotLaw.BitTicket
def encCVYInput : CVYInput ↪ List Bool := encPair encUnary (encList NativeViewSlotLaw.encBitTicket)

abbrev Prepared := Input × (ℕ × List CoefficientView)
def encPrepared : Prepared ↪ List Bool :=
  encPair encInput (encPair encUnary (encList encCoefficientView))

attribute [local irreducible] outer

def prepare (x : Input) : Prepared :=
  let o := outer x
  (x,denseNameCount o,shortTable o)

theorem prepare_polytime : ComputableInPolyTime prepare encInput encPrepared := by
  unfold prepare
  exact id'.prod ((denseNameCount_unary.comp outer_polytime).prod (shortTable_polytime.comp outer_polytime))

def combine (bobName : ℕ → ℕ) (cvyProducer : CVYInput → List Packet)
    (x : Prepared) : List Packet :=
  (cvyProducer (x.2.1,cvyMasses (x.1,x.2.2))).map halfCVY ++ shortPackets bobName x.2.2

theorem combine_polytime {bobName : ℕ → ℕ} {cvyProducer : CVYInput → List Packet}
    (hb : ComputableInPolyTime bobName encNat encNat)
    (hc : ComputableInPolyTime cvyProducer encCVYInput (encList encPacket)) :
    ComputableInPolyTime (combine bobName cvyProducer) encPrepared (encList encPacket) := by
  have x := fst encInput (encPair encUnary (encList encCoefficientView))
  have p := snd encInput (encPair encUnary (encList encCoefficientView))
  have hv := cvyMasses_polytime.comp (x.prod p.snd')
  have hl := (ComputableInPolyTime.map halfCVY_polytime).comp (hc.comp (p.fst'.prod hv))
  exact listAppend' hl ((shortPackets_polytime hb).comp p.snd')

theorem producer_polytime {bobName : ℕ → ℕ} {cvyProducer : CVYInput → List Packet}
    (hb : ComputableInPolyTime bobName encNat encNat)
    (hc : ComputableInPolyTime cvyProducer encCVYInput (encList encPacket)) :
    ComputableInPolyTime (combine bobName cvyProducer ∘ prepare) encInput (encList encPacket) :=
  (combine_polytime hb hc).comp prepare_polytime

end HaltingLCS.NativeKernelPacketTable

#print axioms HaltingLCS.NativeKernelPacketTable.outer_polytime
#print axioms HaltingLCS.NativeKernelPacketTable.cvyMasses_polytime
#print axioms HaltingLCS.NativeKernelPacketTable.shortPackets_polytime
#print axioms HaltingLCS.NativeKernelPacketTable.halfCVY_mass

#print axioms HaltingLCS.NativeKernelPacketTable.producer_polytime
