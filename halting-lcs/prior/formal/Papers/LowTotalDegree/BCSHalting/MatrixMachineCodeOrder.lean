module

public import Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler

/-! Executable coordinate ordering for the concrete machine base layout.
Dependent intermediate word locations are bundled in a sigma code. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineCodeOrder

open HaltingLinearCompiler BaseSlofstraCompiler

variable {I K : Type} (r : K → List I)

abbrev Code := I ⊕ (I ⊕ ((I × I) ⊕ (Unit ⊕ (Bool ⊕ (I ⊕
  ((Σ k : K, Bool × Fin ((r k).length + 1)) ⊕ (Unit ⊕ Unit)))))))

def varCode : Var I K r ≃ Code r where
  toFun
    | .x i => .inl i
    | .y i => .inr (.inl i)
    | .b i j => .inr (.inr (.inl (i, j)))
    | .s => .inr (.inr (.inr (.inl ())))
    | .d b => .inr (.inr (.inr (.inr (.inl b))))
    | .z i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .mid k b i => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, b, i⟩))))))
    | .t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .jprime => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  invFun
    | .inl i => .x i
    | .inr (.inl i) => .y i
    | .inr (.inr (.inl (i, j))) => .b i j
    | .inr (.inr (.inr (.inl _))) => .s
    | .inr (.inr (.inr (.inr (.inl b)))) => .d b
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .z i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, b, i⟩)))))) => .mid k b i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => .t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => .jprime
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | i | ⟨i, j⟩ | ⟨⟩ | b | i | ⟨k, b, i⟩ | ⟨⟩ | ⟨⟩ <;> rfl

instance instEncodableVar [Encodable I] [Encodable K] : Encodable (Var I K r) :=
  Encodable.ofEquiv (Code r) (varCode r)

def niceCode (V C : Type) : NiceVar V C ≃ (V ⊕ V ⊕ V ⊕ V ⊕ Unit ⊕ C) where
  toFun
    | .old x => .inl x
    | .y x => .inr (.inl x)
    | .z x => .inr (.inr (.inl x))
    | .w x => .inr (.inr (.inr (.inl x)))
    | .f => .inr (.inr (.inr (.inr (.inl ()))))
    | .cross x => .inr (.inr (.inr (.inr (.inr x))))
  invFun
    | .inl x => .old x
    | .inr (.inl x) => .y x
    | .inr (.inr (.inl x)) => .z x
    | .inr (.inr (.inr (.inl x))) => .w x
    | .inr (.inr (.inr (.inr (.inl _)))) => .f
    | .inr (.inr (.inr (.inr (.inr x)))) => .cross x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | x | x | x | ⟨⟩ | x <;> rfl

def sixCode (V C : Type) : SixVar V C ≃ (V ⊕ (C × Fin 7)) where
  toFun
    | .old x => .inl x
    | .aux c i => .inr (c, i)
  invFun
    | .inl x => .old x
    | .inr (c, i) => .aux c i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | ⟨c, i⟩ <;> rfl

instance instEncodableNiceVar {V C : Type} [Encodable V] [Encodable C] : Encodable (NiceVar V C) :=
  Encodable.ofEquiv _ (niceCode V C)

instance instEncodableSixVar {V C : Type} [Encodable V] [Encodable C] : Encodable (SixVar V C) :=
  Encodable.ofEquiv _ (sixCode V C)

@[instance_reducible]
def codeOrder [Encodable I] [Encodable K] : LinearOrder (FinalVar (Var I K r) (ConjIdx r)) :=
  LinearOrder.lift' Encodable.encode Encodable.encode_injective

end Papers.LowTotalDegree.BCSHalting.MatrixMachineCodeOrder
