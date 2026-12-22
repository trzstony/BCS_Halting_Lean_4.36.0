import NativeKernelPartialMatrix
import Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients

/-! Semantic kernel of the native binary partial matrix. The target is the
actual ordered kernel check and the source is the full bounded polynomial
coefficient space in exponent/residue order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelPartialMatrixLegal

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSCodeView CVY Tuple
open HaltingLCS.NativeKernelPartialMatrix HaltingLCS.NativePartialResidual
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup HaltingLCS.NativeFieldMasks
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeBinaryNullspace
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeColumns Polynomial
open scoped BigOperators Matrix

noncomputable section

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

def residualIndex (m : ℕ) : Residual m ≃ Fin (2+m) :=
  ((Equiv.sumCongr singletonSlot
    ((Equiv.sumCongr singletonSlot (Equiv.refl (Fin m))).trans finSumFinEquiv)).trans
      finSumFinEquiv).trans (finCongr (by omega))

private theorem listSumIndex {A : Type} {a b : ℕ} (f : Fin a ⊕ Fin b → A) :
    List.ofFn (f ∘ finSumFinEquiv.symm) =
      List.ofFn (f ∘ Sum.inl) ++ List.ofFn (f ∘ Sum.inr) := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact congrArg f (finSumFinEquiv_symm_apply_castAdd i)
  · apply congrArg List.ofFn
    funext j
    exact congrArg f (finSumFinEquiv_symm_apply_natAdd j)

private theorem listCongrFin {A : Type} {a b : ℕ} (e : a = b) (f : Fin a → A) :
    List.ofFn (f ∘ (finCongr e).symm) = List.ofFn f := by subst b; rfl

private theorem entriesIndexed {A : Type} {m : ℕ} (f : Residual m → A) :
    residualEntries f = List.ofFn (f ∘ (residualIndex m).symm) := by
  let inner := Equiv.sumCongr singletonSlot (Equiv.refl (Fin m))
  let outer := Equiv.sumCongr singletonSlot (inner.trans finSumFinEquiv)
  change _ = List.ofFn (((f ∘ outer.symm) ∘ finSumFinEquiv.symm) ∘ (finCongr _).symm)
  rw [listCongrFin,listSumIndex]
  change _ = [f (.inl ())] ++ List.ofFn ((f ∘ Sum.inr ∘ inner.symm) ∘ finSumFinEquiv.symm)
  rw [listSumIndex]
  rfl

def bitIndex (m k : ℕ) : Residual m × Fin k ≃ Fin ((2+m)*k) :=
  (Equiv.prodCongr (residualIndex m) (Equiv.refl (Fin k))).trans finProdFinEquiv

private theorem bitsIndexed {A : Type} {m k : ℕ} (f : Residual m × Fin k → A) :
    (residualEntries (fun r : Residual m => List.ofFn (fun j : Fin k => f (r,j)))).flatten =
      List.ofFn (f ∘ (bitIndex m k).symm) := by
  rw [entriesIndexed,List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he (h : i.val*k+j.val < (2+m)*k) :
      (⟨i.val*k+j.val,h⟩ : Fin ((2+m)*k)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*k+j.val = j.val+k*i.val
    ac_rfl
  change f ((residualIndex m).symm i,j) =
    f ((Equiv.prodCongr (residualIndex m) (Equiv.refl (Fin k))).symm
      (finProdFinEquiv.symm ⟨_,_⟩))
  rw [he,Equiv.symm_apply_apply]
  rfl

variable {n : ℕ} (S : Selected n) (mat : List HaltingLCS.NativeCoefficientRows.Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

def coeffBasis : Q ≃ₗ[Bit] (Fin k₀ → Bit) :=
  coefficientBasis S.modulus S.monic S.degree

private theorem bitValue_read (b : Bit) : bitValue (binaryRead b) = b := by
  have hb := (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) b
  rcases hb with rfl | rfl <;> rfl

private theorem wireIndexed (v : Q) :
    wire S.modulus v = List.ofFn (fun i : Fin k₀ => binaryRead (coeffBasis S v i)) := by
  apply congrArg List.ofFn
  funext i
  change decide ((residueEncode S.modulus S.monic S.degree v).get i = 1) =
    decide (coeffBasis S v i = 1)
  rw [residueEncode_get]
  rfl

def checkBit (z : Pt Q (m₀+m₀)) (v : Fin (partialNodeCount h₀ m₀) → Q)
    (r : Fin ((2+m₀)*k₀)) : Bit :=
  let u := (bitIndex m₀ k₀).symm r
  coeffBasis S (residualMap (MvPolynomial.eval z (D₀).coeff) (v ∘ (D₀).order.symm) u.1) u.2

theorem actualColumn_indexed (z : Pt Q (m₀+m₀)) {d : ℕ} (a : Fin (d+1) × Fin k₀) :
    actualColumn S mat z a =
      List.ofFn (fun r : Fin ((2+m₀)*k₀) =>
        binaryRead (checkBit S mat z (fun i => (coefficientMonomial S a).eval ((D₀).nodes i)) r)) := by
  let g (p : Residual m₀ × Fin k₀) : Bool := binaryRead
    (coeffBasis S (residualMap (MvPolynomial.eval z (D₀).coeff)
      (fun s => (coefficientMonomial S a).eval ((D₀).nodes ((D₀).order.symm s))) p.1) p.2)
  unfold actualColumn
  simp only [wireIndexed]
  exact bitsIndexed g

def linearNodes (d : ℕ) :
    (Fin ((d+1)*k₀) → Bit) →ₗ[Bit] (Fin (partialNodeCount h₀ m₀) → Q) :=
  ∑ i : Fin ((d+1)*k₀), (LinearMap.proj i).smulRight
    (fun j => (coefficientMonomial S (finProdFinEquiv.symm i)).eval ((D₀).nodes j))

private def checkMapOf {F : Type} [Field F] [Algebra Bit F] {h m p k : ℕ}
    (e : F ≃ₗ[Bit] (Fin k → Bit)) (c : F) (order : PartialSlot (Fin h) m → Fin p) :
    (Fin p → F) →ₗ[Bit] (Fin ((2+m)*k) → Bit) :=
  let R : (PartialSlot (Fin h) m → F) →ₗ[Bit] (Residual m → F) :=
    (residualMap c).restrictScalars Bit
  let E : (Fin p → F) →ₗ[Bit] (PartialSlot (Fin h) m → F) :=
    LinearMap.pi (fun s => LinearMap.proj (order s))
  let B : (Residual m → F) →ₗ[Bit] (Fin ((2+m)*k) → Bit) :=
    LinearMap.pi fun t =>
      let u := (bitIndex m k).symm t
      let P : (Residual m → F) →ₗ[Bit] F := LinearMap.proj u.1
      let J : (Fin k → Bit) →ₗ[Bit] Bit := LinearMap.proj u.2
      J.comp (e.toLinearMap.comp P)
  B.comp (R.comp E)

def checkMap (z : Pt Q (m₀+m₀)) :
    (Fin (partialNodeCount h₀ m₀) → Q) →ₗ[Bit] (Fin ((2+m₀)*k₀) → Bit) :=
  checkMapOf (coeffBasis S) (MvPolynomial.eval z (D₀).coeff) (D₀).order.symm

theorem checkMap_apply (z : Pt Q (m₀+m₀)) (v : Fin (partialNodeCount h₀ m₀) → Q)
    (r : Fin ((2+m₀)*k₀)) : checkMap S mat z v r = checkBit S mat z v r := rfl

theorem checkMap_zero_iff (z : Pt Q (m₀+m₀)) (v : Fin (partialNodeCount h₀ m₀) → Q) :
    checkMap S mat z v = 0 ↔ v ∈ (D₀).checkSpace z := by
  let rs := residualMap (MvPolynomial.eval z (D₀).coeff) (v ∘ (D₀).order.symm)
  change _ ↔ rs = 0
  constructor
  · intro h
    funext t
    apply (coeffBasis S).injective
    funext j
    have he := congrFun h (bitIndex m₀ k₀ (t,j))
    rw [checkMap_apply] at he
    simpa [checkBit,rs] using he
  · intro h
    funext t
    rw [checkMap_apply]
    change coeffBasis S (rs _) _ = 0
    rw [h]
    simp

private theorem linearNodes_apply (d : ℕ) (b : Fin ((d+1)*k₀) → Bit)
    (j : Fin (partialNodeCount h₀ m₀)) :
    linearNodes S mat d b j = ∑ i : Fin ((d+1)*k₀),
      b i • (coefficientMonomial S (finProdFinEquiv.symm i)).eval ((D₀).nodes j) := by
  unfold linearNodes
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.smul_apply]

private theorem linearNodes_single (d : ℕ) (i : Fin ((d+1)*k₀)) :
    linearNodes S mat d (Pi.single i 1) =
      fun j => (coefficientMonomial S (finProdFinEquiv.symm i)).eval ((D₀).nodes j) := by
  funext j
  rw [linearNodes_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]

private theorem dot_checkMap (z : Pt Q (m₀+m₀)) (d : ℕ)
    (b : Fin ((d+1)*k₀) → Bit) (r : Fin ((2+m₀)*k₀)) :
    (∑ i, checkBit S mat z
      (fun j => (coefficientMonomial S (finProdFinEquiv.symm i)).eval ((D₀).nodes j)) r * b i) =
      checkMap S mat z (linearNodes S mat d b) r := by
  let R := checkMap S mat z
  let v (i : Fin ((d+1)*k₀)) : Fin (partialNodeCount h₀ m₀) → Q :=
    fun j => (coefficientMonomial S (finProdFinEquiv.symm i)).eval ((D₀).nodes j)
  have he : linearNodes S mat d b = ∑ i, b i • v i := by
    funext j
    simp only [linearNodes_apply,Finset.sum_apply,Pi.smul_apply,v]
  change (∑ i, checkBit S mat z (v i) r * b i) = R (linearNodes S mat d b) r
  rw [he,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change checkBit S mat z (v i) r * b i = b i * R (v i) r
  rw [show R (v i) r = _ from checkMap_apply S mat z (v i) r,mul_comm]

/-- Exact binary nullspace condition of the emitted matrix, on all degree
and residue coefficients; no supplied abstract constraints are used. -/
theorem constraintMatrix_kernel_exact (z : Pt Q (m₀+m₀)) (d : ℕ)
    (b : Fin ((d+1)*k₀) → Bit) :
    b ∈ equations ((d+1)*k₀) (constraintMatrix (fromActual S mat z d)) ↔
      linearNodes S mat d b ∈ (D₀).checkSpace z := by
  rw [← checkMap_zero_iff S mat z,mem_equations,constraintMatrix_exact S mat z d]
  let row (r : ℕ) : List Bool := List.ofFn (fun i : Fin ((d+1)*k₀) =>
    (actualColumn S mat z (finProdFinEquiv.symm i)).getD r false)
  have hrow (r : Fin ((2+m₀)*k₀)) :
      rowVec ((d+1)*k₀) (row r.val) ⬝ᵥ b = checkMap S mat z (linearNodes S mat d b) r := by
    have hlen : (row r.val).length = (d+1)*k₀ := by simp [row]
    have hentry (i : Fin ((d+1)*k₀)) :
        rowVec ((d+1)*k₀) (row r.val) i =
          checkBit S mat z (fun j => (coefficientMonomial S
            (finProdFinEquiv.symm i)).eval ((D₀).nodes j)) r := by
      rw [rowVec_getElem hlen]
      change bitValue ((List.ofFn _)[i.val]'(by simp)) = _
      rw [List.getElem_ofFn,actualColumn_indexed S mat z]
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
      exact bitValue_read _
    simpa only [dotProduct,hentry] using dot_checkMap S mat z d b r
  change (∀ w ∈ (List.range ((2+m₀)*k₀)).map row, rowVec ((d+1)*k₀) w ⬝ᵥ b = 0) ↔ _
  constructor
  · intro h
    funext r
    rw [← hrow]
    exact h _ (List.mem_map.mpr ⟨r.val,List.mem_range.mpr r.isLt,rfl⟩)
  · intro h w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    let j : Fin ((2+m₀)*k₀) := ⟨r,List.mem_range.mp hr⟩
    exact (hrow j).trans (congrFun h j)

def decodePolynomial (d : ℕ) (b : Fin ((d+1)*k₀) → Bit) : Polynomial Q :=
  ∑ i, b i • coefficientMonomial S (finProdFinEquiv.symm i)

theorem decodePolynomial_degree (d : ℕ) (b : Fin ((d+1)*k₀) → Bit) :
    (decodePolynomial S d b).natDegree ≤ d := by
  unfold decodePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (finProdFinEquiv.symm i).1.isLt))

private theorem evalSumScale {F I : Type} [Field F] [Algebra Bit F] [Fintype I]
    (x : F) (u : I → Bit) (P : I → Polynomial F) :
    (∑ i, u i • P i).eval x = ∑ i, u i • (P i).eval x := by
  change Polynomial.evalRingHom x _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Polynomial.eval_smul ..

theorem linearNodes_decode (d : ℕ) (b : Fin ((d+1)*k₀) → Bit) :
    linearNodes S mat d b = fun j => (decodePolynomial S d b).eval ((D₀).nodes j) := by
  funext j
  rw [linearNodes_apply]
  unfold decodePolynomial
  exact (evalSumScale ((D₀).nodes j) b
    (fun i => coefficientMonomial S (finProdFinEquiv.symm i))).symm

private theorem basisVector_entry {k : ℕ} (i j : Fin k) :
    (basisVector i).get j = if j = i then 1 else 0 := by
  change (Vector.ofFn (fun r : Fin k => if r = i then (1 : Bit) else 0))[j.val] = _
  exact Vector.getElem_ofFn j.isLt

private theorem expandThroughEquiv {F : Type} [AddCommGroup F] [Module Bit F] {k : ℕ}
    (e : F ≃ₗ[Bit] (Fin k → Bit)) (v : F) :
    (∑ j : Fin k, e v j • e.symm (basisVector j).get) = v := by
  apply e.injective
  funext j
  rw [map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,LinearEquiv.apply_symm_apply,basisVector_entry,
    mul_ite,mul_one,mul_zero]
  simp

private theorem expandResidue (v : Q) :
    (∑ j : Fin k₀, coeffBasis S v j • residueDecode S.modulus (basisVector j)) = v := by
  have hsymm (j : Fin k₀) : (coeffBasis S).symm (basisVector j).get =
      residueDecode S.modulus (basisVector j) :=
    coefficientBasis_symm_apply S.modulus S.monic S.degree (basisVector j)
  simpa only [hsymm] using expandThroughEquiv (coeffBasis S) v

/-- Every polynomial of the admitted degree is represented in the same
coefficient order whose columns are executed by the native matrix. -/
theorem decodePolynomial_surjective (d : ℕ) (P : Polynomial Q) (hP : P.natDegree ≤ d) :
    ∃ b, decodePolynomial S d b = P := by
  let c (a : Fin (d+1) × Fin k₀) : Bit := coeffBasis S (P.coeff a.1.val) a.2
  let b (i : Fin ((d+1)*k₀)) : Bit := c (finProdFinEquiv.symm i)
  refine ⟨b,?_⟩
  calc
    decodePolynomial S d b = ∑ a : Fin (d+1) × Fin k₀, c a • coefficientMonomial S a :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∑ i : Fin (d+1), ∑ j : Fin k₀, c (i,j) • coefficientMonomial S (i,j) :=
      Fintype.sum_prod_type _
    _ = ∑ i : Fin (d+1), monomial i.val (P.coeff i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [coefficientMonomial,c,smul_monomial]
      rw [← map_sum,expandResidue]
    _ = P := by
      rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
      exact (P.as_sum_range' (d+1) (by omega)).symm

open HaltingLCSKernelCurveCorrection

theorem actualPartialLegal_iff (z : Pt Q (m₀+m₀)) (d : ℕ)
    (word : Slot (B := Q) (D₀).nodes → Bit) :
    word ∈ legalCurve (D₀).nodes (D₀).encode d ((D₀).checkSpace z) ↔
      ∃ b ∈ equations ((d+1)*k₀) (constraintMatrix (fromActual S mat z d)),
        (fun s : Slot (B := Q) (D₀).nodes =>
          (D₀).encode s.2 ((decodePolynomial S d b).eval s.1.val)) = word := by
  rw [legalCurve_iff]
  constructor
  · rintro ⟨P,hdeg,hcheck,hword⟩
    obtain ⟨b,hb⟩ := decodePolynomial_surjective S d P hdeg
    refine ⟨b,?_ ,?_⟩
    · rwa [constraintMatrix_kernel_exact S mat z,linearNodes_decode S mat,hb]
    · rwa [hb]
  · rintro ⟨b,hb,hword⟩
    refine ⟨decodePolynomial S d b,decodePolynomial_degree S d b,?_,hword⟩
    rwa [constraintMatrix_kernel_exact S mat z,linearNodes_decode S mat] at hb

end

end HaltingLCS.NativeKernelPartialMatrixLegal

#print axioms HaltingLCS.NativeKernelPartialMatrixLegal.constraintMatrix_kernel_exact

#print axioms HaltingLCS.NativeKernelPartialMatrixLegal.actualPartialLegal_iff
