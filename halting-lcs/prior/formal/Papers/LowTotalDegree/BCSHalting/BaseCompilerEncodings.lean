module

public import Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
public import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

/-! Explicit natural-number encodings of the named fresh variables. The
encodings reduce to existing constructive encodings for sums, products
and dependent finite indices. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCompilerEncodings

open BaseSlofstraCompiler HaltingLinearCompiler

variable {I K V C : Type}

abbrev NiceCode (V C : Type) := V ⊕ V ⊕ V ⊕ V ⊕ Unit ⊕ C

def niceEquiv : NiceVar V C ≃ NiceCode V C where
  toFun
    | .old i => .inl i
    | .y i => .inr (.inl i)
    | .z i => .inr (.inr (.inl i))
    | .w i => .inr (.inr (.inr (.inl i)))
    | .f => .inr (.inr (.inr (.inr (.inl ()))))
    | .cross c => .inr (.inr (.inr (.inr (.inr c))))
  invFun
    | .inl i => .old i
    | .inr (.inl i) => .y i
    | .inr (.inr (.inl i)) => .z i
    | .inr (.inr (.inr (.inl i))) => .w i
    | .inr (.inr (.inr (.inr (.inl _)))) => .f
    | .inr (.inr (.inr (.inr (.inr c)))) => .cross c
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (i | i | i | i | ⟨⟩ | c); all_goals rfl

instance [Encodable V] [Encodable C] : Encodable (NiceVar V C) :=
  Encodable.ofEquiv _ niceEquiv

abbrev SixCode (V C : Type) := V ⊕ (C × Fin 7)

def sixEquiv : SixVar V C ≃ SixCode V C where
  toFun
    | .old i => .inl i
    | .aux c i => .inr (c, i)
  invFun
    | .inl i => .old i
    | .inr (c, i) => .aux c i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (i | ⟨c, i⟩); all_goals rfl

instance [Encodable V] [Encodable C] : Encodable (SixVar V C) :=
  Encodable.ofEquiv _ sixEquiv

abbrev VarCode (rels : K → List I) :=
  I ⊕ I ⊕ (I × I) ⊕ Unit ⊕ Bool ⊕ I ⊕ (Σ r : K, Bool × Fin ((rels r).length + 1)) ⊕ Unit ⊕ Unit

def varEquiv (rels : K → List I) : Var I K rels ≃ VarCode rels where
  toFun
    | .x i => .inl i
    | .y i => .inr (.inl i)
    | .b i k => .inr (.inr (.inl (i,k)))
    | .s => .inr (.inr (.inr (.inl ())))
    | .d b => .inr (.inr (.inr (.inr (.inl b))))
    | .z i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .mid r b k => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,b,k⟩))))))
    | .t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .jprime => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  invFun
    | .inl i => .x i
    | .inr (.inl i) => .y i
    | .inr (.inr (.inl (i,k))) => .b i k
    | .inr (.inr (.inr (.inl _))) => .s
    | .inr (.inr (.inr (.inr (.inl b)))) => .d b
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .z i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,b,k⟩)))))) => .mid r b k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => .t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => .jprime
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (i | i | ⟨i,k⟩ | ⟨⟩ | b | i | ⟨r,b,k⟩ | ⟨⟩ | ⟨⟩); all_goals rfl

instance [Encodable I] [Encodable K] (rels : K → List I) : Encodable (Var I K rels) :=
  Encodable.ofEquiv _ (varEquiv rels)

end Papers.LowTotalDegree.BCSHalting.BaseCompilerEncodings
