import NativeActualPairedRootCode

/-! Changing the representation of the same executable packet preserves
the decoded occurrence word, its completed law, and raw generator names. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace HaltingLCS.NativeActualPairedRootCode

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeCodeJoinedEmitter (RootPacket)

noncomputable section

def packetGenEquiv {P P' : RootPacket} (h : P = P') :
    Generator (packetLabels P) ≃ Generator (packetLabels P') :=
  Equiv.cast (congrArg (fun Q => Generator (packetLabels Q)) h)

def transportOccurrences {P P' : RootPacket} (h : P = P')
    (F : FourierOccurrences P) : FourierOccurrences P' :=
  h ▸ F

theorem packetGenEquiv_raw {P P' : RootPacket} (h : P = P')
    (a : Generator (packetLabels P)) :
    NativeCodeExtras.genOf (extraInput P') (packetGenEquiv h a) =
      NativeCodeExtras.genOf (extraInput P) a := by
  subst P'
  rfl

theorem transportOccurrences_completed {P P' : RootPacket} (h : P = P')
    (F : FourierOccurrences P) :
    (transportOccurrences h F).completed P' =
      (F.completed P).map (List.map (fun a => (packetGenEquiv h a.1,a.2))) := by
  subst P'
  change F.completed P = (F.completed P).map (List.map (fun a => (a.1,a.2)))
  rw [show (fun a : Generator (packetLabels P) × Bool => (a.1,a.2)) = id from
    funext fun a => Prod.eta a, List.map_id_fun, PMF.map_id]

theorem map_relabel_cancel {A B C : Type} (L : PMF (List (A × Bool)))
    (e : B ≃ A) (f : A → C) :
    (L.map (List.map (fun a => (e.symm a.1,a.2)))).map
      (List.map (fun b => (f (e b.1),b.2))) =
    L.map (List.map (fun a => (f a.1,a.2))) := by
  rw [PMF.map_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, List.map_map]
  congr 1
  funext a
  change (f (e (e.symm a.1)),a.2) = (f a.1,a.2)
  rw [Equiv.apply_symm_apply]

end
end HaltingLCS.NativeActualPairedRootCode

#print axioms HaltingLCS.NativeActualPairedRootCode.transportOccurrences_completed

#print axioms HaltingLCS.NativeActualPairedRootCode.map_relabel_cancel
