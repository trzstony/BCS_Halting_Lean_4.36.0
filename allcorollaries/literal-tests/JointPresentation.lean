import JoinedLaw
import JointPositiveActual
import RationalSupport

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY.Weighted
open Turing HaltingLCS.NormalizedTiling

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

abbrev ExactRegistry := actualRegistry T r hr mark
abbrev ExactTicket := JointTicket (ExactRegistry T r hr mark)

def additiveTicketLaw (q : Root r hr) :=
  HaltingLCSCodePresentation.relatorLaw (codeVector (ExactRegistry T r hr mark) q)
    ((ExactRegistry T r hr mark).law q)

theorem additiveTicketLaw_rational (q : Root r hr) : HasRationalMass (additiveTicketLaw T r hr mark q) :=
  HaltingLCSCodePresentation.relatorLaw_rational _ _ (actualRegistry_rational T r hr mark q)

local instance finiteAdditiveTickets (q : Root r hr) :
    Fintype (CodeWord (ExactRegistry T r hr mark) q) :=
  (HaltingLCSCodePresentation.relatorLaw_finite (codeVector (ExactRegistry T r hr mark) q)
    ((ExactRegistry T r hr mark).law q)).fintype

def additiveTicketWeight (q : Root r hr) (w : CodeWord (ExactRegistry T r hr mark) q) : ℚ :=
  massRat (additiveTicketLaw T r hr mark q) (additiveTicketLaw_rational T r hr mark q) w.val

theorem additiveTicketWeight_pos (q : Root r hr) (w : CodeWord (ExactRegistry T r hr mark) q) :
    0 < additiveTicketWeight T r hr mark q w :=
  massRat_pos (additiveTicketLaw T r hr mark q) (additiveTicketLaw_rational T r hr mark q) w

theorem additiveTicketWeight_total (q : Root r hr) :
    ∑ w, additiveTicketWeight T r hr mark q w = 1 := by
  let : Fintype (additiveTicketLaw T r hr mark q).support := finiteAdditiveTickets T r hr mark q
  exact massRat_support_total (additiveTicketLaw T r hr mark q) (additiveTicketLaw_rational T r hr mark q)

def ticketWeight : ExactTicket T r hr mark → ℚ :=
  joinedWeight (seedWeight r hr _ _ _) (additiveTicketWeight T r hr mark)

theorem ticketWeight_pos (a : ExactTicket T r hr mark) : 0 < ticketWeight T r hr mark a :=
  joinedWeight_pos _ _ (seedWeight_pos r hr _ _ _) (additiveTicketWeight_pos T r hr mark) a

theorem ticketWeight_sum : ∑ a, ticketWeight T r hr mark a = 1 :=
  joinedWeight_normalized _ _ (seedWeight_normalized r hr _ _ _) (additiveTicketWeight_total T r hr mark)

def presentationWord (a : Set.range (actualJointWord T r hr mark)) :
    Word (JointName (ExactRegistry T r hr mark)) := a.val

def presentationWeight (a : Set.range (actualJointWord T r hr mark)) : ℚ :=
  supportedWeight (actualJointWord T r hr mark) (ticketWeight T r hr mark) a

local instance finiteWords : Fintype (Set.range (actualJointWord T r hr mark)) := Fintype.ofFinite _

theorem presentationWeight_pos (x : Set.range (actualJointWord T r hr mark)) :
    0 < presentationWeight T r hr mark x :=
  supportedWeight_pos _ _ (ticketWeight_pos T r hr mark) x

theorem presentationWeight_total : ∑ x, presentationWeight T r hr mark x = 1 :=
  supportedWeight_sum _ _ (ticketWeight_sum T r hr mark)

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.ticketWeight_pos
#print axioms HaltingLCS.LiteralTests.ticketWeight_sum
#print axioms HaltingLCS.LiteralTests.presentationWeight_pos
#print axioms HaltingLCS.LiteralTests.presentationWeight_total
