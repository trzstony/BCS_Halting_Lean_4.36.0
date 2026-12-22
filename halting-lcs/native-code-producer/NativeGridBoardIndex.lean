import NativeGridNumericFactors
import NativeGridFactorVariables

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes
open GridGame GridGame.FixedGame

def finEnum (m : ℕ) : Enumeration (Fin m) :=
  ⟨List.finRange m,List.nodup_finRange _,fun i => List.mem_finRange i⟩

def jointIndex (s : Board) : Fin (dp s) × Fin (dq s) ≃ Fin (dj s) :=
  finProdFinEquiv

def jointEnum (s : Board) : Enumeration (Fin (dp s) × Fin (dq s)) :=
  ⟨(List.finRange (dj s)).map (jointIndex s).symm,
   (List.nodup_finRange _).map (jointIndex s).symm.injective,
   fun i => List.mem_map.mpr ⟨jointIndex s i, List.mem_finRange _, (jointIndex s).symm_apply_apply i⟩⟩

def boardEnums (s : Board) :
    Enums (Fin (nx s)) (Fin (ny s)) (Fin 8) (Fin 2) (Fin (dp s)) (Fin (dq s)) :=
  ⟨finEnum _,finEnum _,finEnum _,finEnum _,finEnum _,finEnum _,jointEnum s⟩

private def left4 (n a m : ℕ) :
    (Fin n × Fin a × Fin m × Fin m) ≃ Fin (n*a*m*m) :=
  (Equiv.prodAssoc (Fin n) (Fin a) (Fin m × Fin m)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))

def boardFactorIndex (s : Board) :
    FactorKey (Fin (nx s)) (Fin (ny s)) (Fin 8) (Fin 2) (Fin (dp s)) (Fin (dq s)) ≃
      Fin (stateCount s + aliceCount s + bobCount s) :=
  ((Equiv.sumCongr
    ((Equiv.prodCongr (jointIndex s) (jointIndex s)).trans finProdFinEquiv)
    (Equiv.sumCongr (left4 (nx s) 8 (dp s)) (left4 (ny s) 2 (dq s)))).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)))

def boolFront : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def boardCoordIndex (s : Board) :
    (FactorKey (Fin (nx s)) (Fin (ny s)) (Fin 8) (Fin 2) (Fin (dp s)) (Fin (dq s)) × Bool)
        ≃ Fin (coordCount s) :=
  ((Equiv.prodCongr (boardFactorIndex s) boolFront).trans finProdFinEquiv).trans
    (finCongr (by simp [coordCount, Nat.mul_comm]))

@[simp] theorem boardCoordIndex_val (s : Board) (k : FactorKey (Fin (nx s)) (Fin (ny s))
    (Fin 8) (Fin 2) (Fin (dp s)) (Fin (dq s))) (b : Bool) :
    (boardCoordIndex s (k,b)).val = 2 * (boardFactorIndex s k).val + (if b then 1 else 0) := by
  cases b
  · change 0 + 2 * (boardFactorIndex s k).val = 2 * (boardFactorIndex s k).val + 0
    omega
  · change 1 + 2 * (boardFactorIndex s k).val = 2 * (boardFactorIndex s k).val + 1
    omega

@[simp] theorem board_state_index (s : Board) (i j : Fin (dp s) × Fin (dq s)) :
    (boardFactorIndex s (.inl (i,j))).val = (jointIndex s i).val * dj s + (jointIndex s j).val := by
  change (jointIndex s j).val + dj s * (jointIndex s i).val = _
  ring

@[simp] theorem board_alice_index (s : Board) (x : Fin (nx s)) (a : Fin 8) (i j : Fin (dp s)) :
    (boardFactorIndex s (.inr (.inl (x,a,i,j)))).val =
      stateCount s + (((x.val*8 + a.val)*dp s + i.val)*dp s + j.val) := by
  change stateCount s + (j.val + dp s * (i.val + dp s * (a.val + 8 * x.val))) = _
  ring

@[simp] theorem board_bob_index (s : Board) (y : Fin (ny s)) (b : Fin 2) (i j : Fin (dq s)) :
    (boardFactorIndex s (.inr (.inr (y,b,i,j)))).val =
      stateCount s + aliceCount s + (((y.val*2 + b.val)*dq s + i.val)*dq s + j.val) := by
  change (stateCount s + aliceCount s) + (j.val + dq s * (i.val + dq s * (b.val + 2 * y.val))) = _
  ring

private theorem compile_varPair {d : ℕ} (i j : Fin d) :
    (CExpr.varPair i j).compile = cpVar i.val j.val := by rfl

theorem state_factor_eq (s : Board) (i j : Fin (dp s) × Fin (dq s)) :
    (((symbolic (boardCoordIndex s)).state i j)).compile =
      stateFactor s ((jointIndex s i).val,(jointIndex s j).val) := by
  simp [symbolic,variablePair,compile_varPair,stateFactor,coords]

theorem alice_factor_eq (s : Board) (x : Fin (nx s)) (a : Fin 8) (i j : Fin (dp s)) :
    (((symbolic (boardCoordIndex s)).alice x a i j)).compile =
      aliceFactor s x.val a.val i.val j.val := by
  simp [symbolic,variablePair,compile_varPair,aliceFactor,coords]

theorem bob_factor_eq (s : Board) (y : Fin (ny s)) (b : Fin 2) (i j : Fin (dq s)) :
    (((symbolic (boardCoordIndex s)).bob y b i j)).compile =
      bobFactor s y.val b.val i.val j.val := by
  simp [symbolic,variablePair,compile_varPair,bobFactor,coords]

end HaltingLCS.NativeGridFeasibility
