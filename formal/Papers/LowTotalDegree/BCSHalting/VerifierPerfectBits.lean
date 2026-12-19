module

public import Papers.LowTotalDegree.BCSHalting.ConcreteLocalVerifier
public import Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier

/-! Perfect honest bits for affine polynomial evaluations and their
line-private slope evaluations. Both local and comparison parities are
checked over the original binary affine constraint. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VerifierPerfectBits

open ThreeVariableVerifierCore LocalVerifierSampler ConcreteComparisonVerifier
open SampledComparisonGame

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {k n : ℕ}

def zbit (z : ZMod 2) : Bool := decide (z ≠ 0)

theorem zbit_add (a b : ZMod 2) : zbit (a + b) = Bool.xor (zbit a) (zbit b) := by
  fin_cases a <;> fin_cases b <;> decide

noncomputable def tbit (z : F) : Bool := zbit (Algebra.trace (ZMod 2) F z)

omit [Fintype F] [DecidableEq F] in
theorem tbit_add (a b : F) : tbit (a + b) = Bool.xor (tbit a) (tbit b) := by
  rw [tbit, map_add, zbit_add]
  rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem tbit_zero : tbit (0 : F) = false := by
  simp [tbit, zbit]

def packed (f : Fin 3 → Bool) : Answer := (f 0, f 1, f 2)

@[simp] theorem response_packed (f : Fin 3 → Bool) (i : Fin 3) :
    responseAtSlot (packed f) i = f i := by
  fin_cases i <;> rfl

/-- The same honest polynomial viewed in the two kinds of names on a line. -/
noncomputable def addressBit (L : (Fin n → F) →ₗ[F] F) (l : Line F n) :
    ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → Bool :=
  Sum.elim (fun p => tbit (p.2.val * L p.1)) (fun w => tbit (w.val * L (direction l)))

noncomputable def word (L : (Fin n → F) →ₗ[F] F) (l : Line F n) (a : F × F) : F :=
  a.1 * L (base l) + a.2 * L (direction l)

omit [Algebra (ZMod 2) F] in
theorem word_add (L : (Fin n → F) →ₗ[F] F) (l : Line F n) (a b : F × F) :
    word L l (a + b) = word L l a + word L l b := by
  simp only [word, Prod.fst_add, Prod.snd_add, add_mul]
  ring

theorem addressBit_eq_word (L : (Fin n → F) →ₗ[F] F) (l : Line F n) (a : Index F) :
    addressBit L l (address l a) = tbit (word L l a.val) := by
  by_cases ha : a.val.1 = 0
  · simp [addressBit, address, ha, word]
  · simp only [addressBit, address, dite_eq_right ha, Sum.elim_inl, point, map_add,
      LinearMap.map_smul, smul_eq_mul, word]
    congr 1
    field_simp

theorem local_parity [CharP F 2] (L : (Fin n → F) →ₗ[F] F)
    (l : Line F n) (p : DistinctPair F) :
    parity3 (packed fun i => addressBit L l (address l (entry p i))) = false := by
  simp only [packed, parity3, addressBit_eq_word]
  change Bool.xor (Bool.xor (tbit (word L l p.val.1.val)) (tbit (word L l p.val.2.val)))
    (tbit (word L l (p.val.1.val + p.val.2.val))) = false
  rw [← tbit_add, ← tbit_add, word_add, CharTwo.add_self_eq_zero, tbit_zero]

def extend {n : ℕ} (a : Fin n → ZMod 2) : Fin n → F :=
  fun i => algebraMap (ZMod 2) F (a i)

def evalRight (a : Fin n → ZMod 2) : (Fin n → F) →ₗ[F] F where
  toFun h := h ⬝ᵥ extend a
  map_add' h j := add_dotProduct h j _
  map_smul' r h := smul_dotProduct r h _

def evalLeft (a : Fin n → ZMod 2) : (Fin (n + 1) → F) →ₗ[F] F where
  toFun h := Fin.init h ⬝ᵥ extend a
  map_add' h j := add_dotProduct (Fin.init h) (Fin.init j) _
  map_smul' r h := smul_dotProduct r (Fin.init h) _

omit [Fintype F] [DecidableEq F] in
theorem extend_signed (D : AffineGameReuse.Data X Y k) (x : X) (y : Y)
    (a : Fin (D.width x) → ZMod 2) :
    extend (F := F) (D.signedAnswer x y a) =
      (originalLinear D x y).mulVec (extend a) + extend (D.offset x y) := by
  funext i
  simp only [extend, AffineGameReuse.Data.signedAnswer, map_add, map_sum, map_mul, Matrix.mulVec,
    dotProduct, originalLinear, Pi.add_apply]

/-- Evaluate the three comparison bits on the single left outcome, with the
right outcome obtained by the original binary affine map. -/
noncomputable def comparisonAnswer [CharP F 2] (D : AffineGameReuse.Data X Y k)
    (o : Outer F) (x : X) (y : Y) (h : Fin (D.width x) → F) (s : Fin k → F)
    (a : Fin (D.width x) → ZMod 2) : Answer :=
  (tbit (o.1.val * (h ⬝ᵥ extend a)),
   tbit (o.1.val * ((h + (originalLinear D x y).transpose.mulVec s) ⬝ᵥ extend a)),
   tbit (o.1.val * (s ⬝ᵥ extend (D.signedAnswer x y a))))

omit [Fintype F] [DecidableEq F] in
theorem comparison_parity [CharP F 2] (D : AffineGameReuse.Data X Y k)
    (o : Outer F) (x : X) (y : Y) (h : Fin (D.width x) → F) (s : Fin k → F)
    (a : Fin (D.width x) → ZMod 2) :
    parity3 (comparisonAnswer D o x y h s a) = (actualRow D o x y h s).2 := by
  simp only [comparisonAnswer, parity3, ← tbit_add, extend_signed, dotProduct_add,
    add_dotProduct, actualRow]
  have hswap : s ⬝ᵥ (originalLinear D x y).mulVec (extend a) =
      (originalLinear D x y).transpose.mulVec s ⬝ᵥ extend a :=
    (Matrix.dotProduct_transpose_mulVec (originalLinear D x y) (extend a) s).symm.trans
      (dotProduct_comm _ _)
  rw [hswap]
  let z := h ⬝ᵥ (extend a : Fin (D.width x) → F)
  let w := (originalLinear D x y).transpose.mulVec s ⬝ᵥ (extend a : Fin (D.width x) → F)
  let c := s ⬝ᵥ (extend (D.offset x y) : Fin k → F)
  change tbit (o.1.val * z + o.1.val * (z + w) + o.1.val * (w + c)) = _
  have he : z + (z + w) + (w + c) = c := by rw [CharTwo.add_cancel_left, CharTwo.add_cancel_left]
  rw [← mul_add, ← mul_add, he]
  unfold tbit zbit comparisonRhs
  congr 2
  dsimp only [c]
  rw [dotProduct_comm, smul_dotProduct, smul_eq_mul]
  rfl

end Papers.LowTotalDegree.BCSHalting.VerifierPerfectBits
