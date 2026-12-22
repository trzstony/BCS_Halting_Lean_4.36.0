import NativeCodeScopedTags

namespace HaltingLCS.NativeCodeScopedTags

theorem identify_inj_on (l : Catalogue) (a b : NativeCodeFourierWords.Name) (ha : a ∈ l)
    (h : identify (l,a) = identify (l,b)) : a = b := by
  let _ : BEq NativeCodeFourierWords.Name := instBEqOfDecidableEq
  have hi : l.idxOf a = l.idxOf b := congrArg (fun g : Raw => g.2.1) h
  exact (List.idxOf_inj ha).mp hi

end HaltingLCS.NativeCodeScopedTags

#print axioms HaltingLCS.NativeCodeScopedTags.identify_inj_on
