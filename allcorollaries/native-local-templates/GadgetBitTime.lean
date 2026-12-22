import GadgetNumericNames
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Executable expansion of a fixed local-template instruction list. The
parameters are binary slot values and rational masses; the only unary values
come from positions in the explicitly supplied occurrence lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime
theorem gadgetPair {X : Type} {enc : X ↪ List Bool} {f g : X → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => Nat.pair (f x) (g x)) enc encNat := by
  unfold Nat.pair
  exact ite_decide (binary_lt' hf hg) (binary_add' (binary_mul' hg hg) hf)
    (binary_add' (binary_add' (binary_mul' hf hf) hf) hg)

abbrev NumRow := Packet ℕ
abbrev Weight := ℕ × ℕ
abbrev WeightedRows := List (NumRow × Weight)
abbrev ScopeInput := ℕ × (List ℕ × Weight)
abbrev Ref := ℕ ⊕ ℕ

def encMass : Weight ↪ List Bool := encPair encNat encNat
def encRow : NumRow ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encBool))
def encWeightedRows : WeightedRows ↪ List Bool := encList (encPair encRow encMass)
def encScope : ScopeInput ↪ List Bool := encPair encNat (encPair (encList encNat) encMass)

def renderName (x : ScopeInput) : Ref → ℕ
  | .inl i => Nat.pair 0 (x.2.1.getD i 0)
  | .inr i => privateCode x.1 i

theorem renderName_polytime (r : Ref) :
    ComputableInPolyTime (fun x : ScopeInput => renderName x r) encScope encNat := by
  have h : ComputableInPolyTime (id : ScopeInput → ScopeInput) encScope encScope := id'
  rcases r with i|i
  · exact gadgetPair (const 0) (listGetDWithInput h.snd'.fst' (const i) 0)
  · exact gadgetPair (const 1) (gadgetPair h.fst' (const i))

def renderRow (x : ScopeInput) (r : Packet Ref) : NumRow :=
  packetMap (renderName x) r

theorem renderRow_polytime (r : Packet Ref) :
    ComputableInPolyTime (fun x : ScopeInput => renderRow x r) encScope encRow :=
  (renderName_polytime r.1).prod ((renderName_polytime r.2.1).prod
    ((renderName_polytime r.2.2.1).prod (const r.2.2.2)))

def renderWeighted (divisor : ℕ) (rows : List (Packet Ref)) (x : ScopeInput) : WeightedRows :=
  rows.map fun r => (renderRow x r, (x.2.2.1, x.2.2.2 * (divisor * rows.length)))

theorem renderWeighted_polytime (divisor : ℕ) (rows : List (Packet Ref)) :
    ComputableInPolyTime (renderWeighted divisor rows) encScope encWeightedRows := by
  have h : ComputableInPolyTime (id : ScopeInput → ScopeInput) encScope encScope := id'
  exact mapConst rows (fun r _ => (renderRow_polytime r).prod
    (h.snd'.snd'.fst'.prod (binary_mul' h.snd'.snd'.snd' (const (divisor * rows.length)))))

abbrev TableInput := List (ℕ × (List ℕ × Weight))
abbrev Library := ℕ → List (Packet Ref)
def encTemplateInput : (ℕ × (List ℕ × Weight)) ↪ List Bool := encPair encNat (encPair (encList encNat) encMass)

def evalLibrary : List (ℕ × List (Packet Ref)) → ℕ → List (Packet Ref)
  | [], _ => []
  | (k, t) :: more, i => if k = i then t else evalLibrary more i

abbrev IndexedTemplate := (ℕ × (List ℕ × Weight)) × ℕ
def encIndexed : IndexedTemplate ↪ List Bool := encPair encTemplateInput encUnary

def runIndexed (divisor : ℕ) (lib : List (ℕ × List (Packet Ref))) (x : IndexedTemplate) :
    WeightedRows :=
  renderWeighted divisor (evalLibrary lib x.1.1) (x.2,x.1.2)

theorem runIndexed_polytime (divisor : ℕ) (lib : List (ℕ × List (Packet Ref))) :
    ComputableInPolyTime (runIndexed divisor lib) encIndexed encWeightedRows := by
  have h : ComputableInPolyTime (id : IndexedTemplate → IndexedTemplate) encIndexed encIndexed := id'
  have hScope : ComputableInPolyTime (fun x : IndexedTemplate => (x.2,x.1.2)) encIndexed encScope :=
    (unary_to_binary.comp h.snd').prod h.fst'.snd'
  induction lib with
  | nil => exact (renderWeighted_polytime divisor []).comp hScope
  | cons entry tail ih =>
    obtain ⟨k,rows⟩ := entry
    have test : ComputableInPolyTime (fun x : IndexedTemplate => decide (k = x.1.1)) encIndexed encBool := by
      exact decide_eq' (const (encOut := encNat) k) h.fst'.fst'
    convert test.ite ((renderWeighted_polytime divisor rows).comp hScope) ih using 1
    funext x
    by_cases hx : k = x.1.1 <;> simp [runIndexed, evalLibrary, hx]

def runTable (divisor : ℕ) (lib : List (ℕ × List (Packet Ref))) (x : TableInput) : WeightedRows :=
  x.zipIdx.flatMap (runIndexed divisor lib)

theorem runTable_polytime (divisor : ℕ) (lib : List (ℕ × List (Packet Ref))) :
    ComputableInPolyTime (runTable divisor lib) (encList encTemplateInput) encWeightedRows := by
  exact flatMapWithInput (zipIdx encTemplateInput)
    ((runIndexed_polytime divisor lib).comp (snd (encList encTemplateInput) encIndexed))

end HaltingLCS.NativeLocalTemplates
