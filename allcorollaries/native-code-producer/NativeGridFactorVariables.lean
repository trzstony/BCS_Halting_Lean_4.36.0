import NativeGridGameResidual

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility.GridGame.FixedGame

variable {d : ℕ} {X Y A B P Q : Type}

abbrev FactorKey (X Y A B P Q : Type) :=
  ((P × Q) × (P × Q)) ⊕ ((X × A × P × P) ⊕ (Y × B × Q × Q))

def variablePair (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (k : FactorKey X Y A B P Q) : CExpr d :=
  CExpr.varPair (e (k,false)) (e (k,true))

def symbolic (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d) :
    Factors d X Y A B P Q :=
  ⟨fun i j => variablePair e (.inl (i,j)),
    fun x a i j => variablePair e (.inr (.inl (x,a,i,j))),
    fun y b i j => variablePair e (.inr (.inr (y,b,i,j)))⟩

noncomputable def packedPoint (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (v : FactorKey X Y A B P Q → ℂ) : Fin d → ℝ :=
  fun i => ((if (e.symm i).2 then (v (e.symm i).1).im
    else (v (e.symm i).1).re)+1)/2

theorem packedPoint_mem (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (v : FactorKey X Y A B P Q → ℂ)
    (hv : ∀ k, |(v k).re| ≤ 1 ∧ |(v k).im| ≤ 1) : packedPoint e v ∈ cube d := by
  intro i _
  have hre := abs_le.mp (hv (e.symm i).1).1
  have him := abs_le.mp (hv (e.symm i).1).2
  simp only [packedPoint]
  split <;> constructor <;> linarith

theorem eval_variablePair (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (v : FactorKey X Y A B P Q → ℂ) (k : FactorKey X Y A B P Q) :
    (variablePair e k).eval (packedPoint e v) = v k := by
  rw [variablePair, CExpr.eval_varPair]
  apply Complex.ext <;> simp [packedPoint] <;> ring

theorem eval_symbolic_state (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (v : FactorKey X Y A B P Q → ℂ) :
    MatrixExpr.eval (symbolic e).state (packedPoint e v) = fun i j => v (.inl (i,j)) := by
  ext i j
  exact eval_variablePair e v (.inl (i,j))

theorem eval_symbolic_alice (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (v : FactorKey X Y A B P Q → ℂ) (x : X) (a : A) :
    MatrixExpr.eval ((symbolic e).alice x a) (packedPoint e v) =
      fun i j => v (.inr (.inl (x,a,i,j))) := by
  ext i j
  exact eval_variablePair e v (.inr (.inl (x,a,i,j)))

theorem eval_symbolic_bob (e : (FactorKey X Y A B P Q × Bool) ≃ Fin d)
    (v : FactorKey X Y A B P Q → ℂ) (y : Y) (b : B) :
    MatrixExpr.eval ((symbolic e).bob y b) (packedPoint e v) =
      fun i j => v (.inr (.inr (y,b,i,j))) := by
  ext i j
  exact eval_variablePair e v (.inr (.inr (y,b,i,j)))

end HaltingLCS.NativeGridFeasibility.GridGame.FixedGame

#print axioms HaltingLCS.NativeGridFeasibility.GridGame.FixedGame.eval_variablePair
