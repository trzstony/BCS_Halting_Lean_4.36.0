import GadgetRows

/-! Bounded local slots are numbered by executable product/sum enumerations.
No row enumeration depends on the magnitudes of the public names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Papers.LowTotalDegree.BCSHalting
open BaseSlofstraCompiler
open HaltingLCS.LocalWord

variable {A V C : Type}

def innerEquiv (n : ℕ) : Fin (n - 1) ≃ InnerPos n where
  toFun i := ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
    by change 0 < i.val + 1; omega, by change i.val + 1 < n; have := i.isLt; omega⟩
  invFun i := ⟨i.val.val - 1, by have := i.property.1; have := i.property.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Subtype.ext (Fin.ext (by have := i.property.1; dsimp; omega))

abbrev WordShape (A : Type) (n : ℕ) :=
  A ⊕ A ⊕ (A × A) ⊕ Unit ⊕ Bool ⊕ A ⊕ (Bool × InnerPos n)

def wordShape (A : Type) (n : ℕ) : WordShape A n ≃ LocalWord.Var A n where
  toFun
    | .inl i => .x i
    | .inr (.inl i) => .y i
    | .inr (.inr (.inl (i,j))) => .b i j
    | .inr (.inr (.inr (.inl ()))) => .s
    | .inr (.inr (.inr (.inr (.inl b)))) => .d b
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .z i
    | .inr (.inr (.inr (.inr (.inr (.inr (b,p)))))) => .mid b p
  invFun
    | .x i => .inl i
    | .y i => .inr (.inl i)
    | .b i j => .inr (.inr (.inl (i,j)))
    | .s => .inr (.inr (.inr (.inl ())))
    | .d b => .inr (.inr (.inr (.inr (.inl b))))
    | .z i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .mid b p => .inr (.inr (.inr (.inr (.inr (.inr (b,p))))))
  left_inv := by rintro (i|i|⟨i,j⟩|⟨⟩|b|i|⟨b,p⟩) <;> rfl
  right_inv := by intro v; cases v <;> rfl

def wordVars (a : Enumeration A) (n : ℕ) : Enumeration (LocalWord.Var A n) :=
  let e := (Enumeration.fin (n - 1)).map (innerEquiv n)
  (a.sum (a.sum ((a.prod a).sum (Enumeration.unit.sum
    (Enumeration.bool.sum (a.sum (Enumeration.bool.prod e))))))).map (wordShape A n)

def wordConditions (a : Enumeration A) (n : ℕ) : Enumeration (ConjIdx A n) :=
  a.sum ((a.prod Enumeration.bool).sum (Enumeration.bool.prod (Enumeration.fin n)))

def wordRows (a : Enumeration A) (n : ℕ) : Enumeration (LRow A n) :=
  finalRows (a.prod a) (wordVars a n) (wordConditions a n)

def niceShape (V C : Type) : V ⊕ V ⊕ V ⊕ V ⊕ Unit ⊕ C ≃ NiceVar V C where
  toFun
    | .inl v => .old v
    | .inr (.inl v) => .y v
    | .inr (.inr (.inl v)) => .z v
    | .inr (.inr (.inr (.inl v))) => .w v
    | .inr (.inr (.inr (.inr (.inl ())))) => .f
    | .inr (.inr (.inr (.inr (.inr c)))) => .cross c
  invFun
    | .old v => .inl v
    | .y v => .inr (.inl v)
    | .z v => .inr (.inr (.inl v))
    | .w v => .inr (.inr (.inr (.inl v)))
    | .f => .inr (.inr (.inr (.inr (.inl ()))))
    | .cross c => .inr (.inr (.inr (.inr (.inr c))))
  left_inv := by rintro (v|v|v|v|⟨⟩|c) <;> rfl
  right_inv := by intro v; cases v <;> rfl

def sixShape (V C : Type) : V ⊕ (C × Fin 7) ≃ SixVar V C where
  toFun
    | .inl v => .old v
    | .inr (c,i) => .aux c i
  invFun
    | .old v => .inl v
    | .aux c i => .inr (c,i)
  left_inv := by rintro (v|⟨c,i⟩) <;> rfl
  right_inv := by intro v; cases v <;> rfl

def finalVars (vs : Enumeration V) (cs : Enumeration C) : Enumeration (FinalVar V C) :=
  let ns := (vs.sum (vs.sum (vs.sum (vs.sum (Enumeration.unit.sum cs))))).map (niceShape V C)
  (ns.sum ((vs.sum cs).prod (Enumeration.fin 7))).map (sixShape _ _)

def supportedRows {I : Type} [DecidableEq I] (w : List I) :
    Enumeration (LRow (Names w) (supportedWord w).length) :=
  wordRows (Enumeration.ofWord w) (supportedWord w).length

def supportedVars {I : Type} [DecidableEq I] (w : List I) :
    Enumeration (LVar (Names w) (supportedWord w).length) :=
  finalVars (wordVars (Enumeration.ofWord w) (supportedWord w).length)
    (wordConditions (Enumeration.ofWord w) (supportedWord w).length)

end HaltingLCS.NativeLocalTemplates
