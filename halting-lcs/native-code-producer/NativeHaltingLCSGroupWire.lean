import NativeHaltingLCSDiagonal

set_option autoImplicit false

namespace HaltingLCS.NativeHaltingLCSSpecification

open NativeRowSyntax (FinalWord NameWord)
open Papers.LowTotalDegree.BCSHalting
open NumericWireCode PrimitiveGaussianCodes

def toGroupRow (r : FinalWord) : RowCode :=
  (Encodable.encode r.1, Encodable.encode r.2.1, Encodable.encode r.2.2.1, r.2.2.2, oneCode)

def groupRows (L : List FinalWord) : List RowCode := L.map toGroupRow

theorem toGroupRow_rec : Primrec toGroupRow := by
  let en : Primrec (Encodable.encode (α := NameWord)) := Primrec.encode
  exact (en.comp Primrec.fst).pair
    ((en.comp (Primrec.fst.comp Primrec.snd)).pair
      ((en.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const _))))

theorem groupRows_rec : Primrec groupRows :=
  Primrec.list_map Primrec.id (toGroupRow_rec.comp Primrec.snd).to₂

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.groupRows_rec
