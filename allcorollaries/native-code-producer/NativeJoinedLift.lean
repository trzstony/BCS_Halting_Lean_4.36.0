import NativeJoinedRenaming

/-! Recover typed rows from the actual numeric occurrence list by an
inverse on the supported names. Every index and rational weight is
unchanged; coverage is only needed on letters the program emits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeCodeWeightedJoin

noncomputable section
variable {A B : Type} (e : A ↪ B) [Nonempty A]

def WordCovered (w : Word B) : Prop := ∀ a ∈ w, a.1 ∈ Set.range e
def RowsCovered (r : Rows B) : Prop := ∀ w ∈ r, WordCovered e w.1
def InputCovered (p : Input B) : Prop :=
  RowsCovered e p.1 ∧ (∀ q ∈ p.2.1, RowsCovered e q.1 ∧ RowsCovered e q.2) ∧ WordCovered e p.2.2

def lowerName : B → A := Function.invFun e

theorem lowerName_left (a : A) : lowerName e (e a) = a :=
  Function.leftInverse_invFun e.injective a

theorem lowerName_right {b : B} (h : b ∈ Set.range e) : e (lowerName e b) = b := by
  obtain ⟨a,rfl⟩ := h
  rw [lowerName_left]

theorem renameWord_roundtrip (w : Word B) (h : WordCovered e w) :
    renameWord e (renameWord (lowerName e) w) = w := by
  simp only [renameWord,List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext (lowerName_right e (h a ha)) rfl

theorem renameRows_roundtrip (r : Rows B) (h : RowsCovered e r) :
    renameRows e (renameRows (lowerName e) r) = r := by
  simp only [renameRows,List.map_map]
  conv_rhs => rw [← List.map_id r]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext (renameWord_roundtrip e a.1 (h a ha)) rfl

def lowerInput (p : Input B) : Input A := renameInput (lowerName e) p

theorem renameInput_lowerInput (p : Input B) (h : InputCovered e p) :
    renameInput e (lowerInput e p) = p := by
  rcases p with ⟨r,qs,w⟩
  obtain ⟨hr,hq,hw⟩ := h
  apply Prod.ext (renameRows_roundtrip e r hr)
  apply Prod.ext _ (renameWord_roundtrip e w hw)
  change (qs.map (renameRoot (lowerName e))).map (renameRoot e) = qs
  rw [List.map_map]
  conv_rhs => rw [← List.map_id qs]
  apply List.map_congr_left
  intro q hq'
  exact Prod.ext (renameRows_roundtrip e q.1 (hq q hq').1)
    (renameRows_roundtrip e q.2 (hq q hq').2)

theorem encode_lower_assemble (p : Input B) (h : InputCovered e p) :
    renameOutput e (assemble (lowerInput e p)) = assemble p := by
  rw [rename_assemble, renameInput_lowerInput e p h]

end
end HaltingLCS.NativeCodeWeightedJoin

#print axioms HaltingLCS.NativeCodeWeightedJoin.encode_lower_assemble
