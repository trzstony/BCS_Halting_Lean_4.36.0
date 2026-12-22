import NativeActualComparisonChart
import NativeCVYComparisonMaps
import NativeKernelBranchImagesCore

/-! Each emitted comparison column is the image of the corresponding
unit vector under the actual chart comparison. The choice of a legal
basis is not supplied by the caller: it is the result of imageBasis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600

namespace HaltingLCS.NativeActualComparisonChart

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSCodeView
open CVYBase (Bits bitCoordinates)
open NativeBinarySelection NativeLegalCoordinates NativeLegalViewPackets
open NativeOrderedViewFidelity (Witness)
open NativeConcreteKernel (K wire)
open NativeGeneralComparison NativeCVYComparisonMaps
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitNativeFieldLabel
open Tuple
open scoped BigOperators

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

/-- Matrix columns in numerical order. The two enumeration maps specify the
actual input and output coordinate types, not abstract linear bases. -/
def columns {A B : Type} [DecidableEq A] {a b : ℕ}
    (f : Bits A →ₗ[Bit] Bits B) (ea : Fin a → A) (eb : Fin b → B) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => decide (f (Pi.single (ea i) 1) (eb j) = 1)

def oneBit (_ : Fin 1) : Unit := ()

theorem columns_id (e : ℕ) : columns (LinearMap.id : Bits (Fin e) →ₗ[Bit] _) id id =
    Cslib.BitString.listSingles e := by
  rw [Cslib.BitString.listSingles_eq_ofFn]
  unfold columns
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change decide ((Pi.single i (1 : Bit) : Bits (Fin e)) j = 1) =
    (Pi.single i true : Fin e → Bool) j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    rfl

theorem columns_id_unit : columns (LinearMap.id : Bits Unit →ₗ[Bit] _) oneBit oneBit =
    [[true]] := by
  simp [columns, oneBit, List.ofFn_succ]

/-- Transport a comparison to the finite numerical types used by the
packet pullback theorem, including the singleton bit coordinate. -/
def coordinateIso {A : Type} {a : ℕ} (e : Fin a ≃ A) :
    Bits A ≃ₗ[Bit] Bits (Fin a) :=
  LinearEquiv.funCongrLeft Bit Bit e

def numericMap {A B : Type} {a b : ℕ}
    (L : Bits A →ₗ[Bit] Bits B) (ea : Fin a ≃ A) (eb : Fin b ≃ B) :
    Bits (Fin a) →ₗ[Bit] Bits (Fin b) :=
  (coordinateIso eb).toLinearMap.comp (L.comp (coordinateIso ea).symm.toLinearMap)

def oneEquiv : Fin 1 ≃ Unit :=
  ⟨oneBit, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

private theorem coordinateIso_symm_single {A : Type} [DecidableEq A] {a : ℕ}
    (e : Fin a ≃ A) (i : Fin a) :
    (coordinateIso e).symm (Pi.single i 1) = Pi.single (e i) 1 := by
  funext x
  obtain ⟨j,rfl⟩ := e.surjective x
  change (Pi.single i (1 : Bit) : Bits (Fin a)) (e.symm (e j)) =
    (Pi.single (e i) (1 : Bit) : Bits A) (e j)
  simp [Pi.single_apply, Equiv.apply_eq_iff_eq]

theorem columns_numeric {A B : Type} [DecidableEq A] {a b : ℕ}
    (L : Bits A →ₗ[Bit] Bits B) (ea : Fin a ≃ A) (eb : Fin b ≃ B) :
    columns L ea eb = NativeCodePulledMasks.columns (numericMap L ea eb) := by
  unfold columns NativeCodePulledMasks.columns
  apply congrArg List.ofFn
  funext i
  change _ = List.ofFn (fun j => decide (L ((coordinateIso ea).symm (Pi.single i 1))
    (eb j) = 1))
  rw [coordinateIso_symm_single]

theorem pulledMask_numeric {A B : Type} [Fintype B] [DecidableEq A] {a b : ℕ}
    (L : Bits A →ₗ[Bit] Bits B) (ea : Fin a ≃ A) (eb : Fin b ≃ B) (w : Bits B) :
    CVYBase.pulledMask (numericMap L ea eb) (coordinateIso eb w) =
      coordinateIso ea (CVYBase.pulledMask L w) := by
  funext i
  change (∑ j : Fin b, L ((coordinateIso ea).symm (Pi.single i 1)) (eb j) * w (eb j)) =
    ∑ j : B, L (Pi.single (ea i) 1) j * w j
  rw [coordinateIso_symm_single]
  exact eb.sum_comp (fun j : B => L (Pi.single (ea i) 1) j * w j)

variable {e : ℕ} (M : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = e)]

theorem wire_chart_field (x : K M) :
    wire M x = List.ofFn (fun i => decide (fieldCoordinates M x i = 1)) := by
  unfold wire residueBoolWord
  simp only [residueEncode_get, fieldCoordinates]
  rfl

theorem fieldCoordinates_symm_single (i : Fin e) :
    (fieldCoordinates M).symm (Pi.single i 1) = residueDecode M (basisVector i) := by
  apply (fieldCoordinates M).injective
  rw [LinearEquiv.apply_symm_apply]
  change Pi.single i (1 : Bit) = coefficientBasis M Fact.out Fact.out (residueDecode M (basisVector i))
  rw [coefficientBasis_decode]
  funext j
  change (Pi.single i (1 : Bit) : Bits (Fin e)) j = (Vector.ofFn (fun a : Fin e => if a = i then (1 : Bit) else 0)).get j
  rw [show (Vector.ofFn (fun a : Fin e => if a = i then (1 : Bit) else 0)).get j =
    (if j = i then 1 else 0) from Vector.getElem_ofFn j.isLt]
  simp [Pi.single_apply]

private theorem coefficientCoordinates_apply_prod (s : ℕ) (x : Coefficients (K M) s)
    (j : Fin (s+1)) (i : Fin e) :
    coefficientCoordinates M s x (finProdFinEquiv (j,i)) = fieldCoordinates M (x j) i := by
  let p : Fin (s+1) × Fin e := finProdFinEquiv.symm (finProdFinEquiv (j,i))
  change fieldCoordinates M (x p.1) p.2 = _
  have hp : p = (j,i) := finProdFinEquiv.symm_apply_apply (j,i)
  rw [hp]

theorem coefficientCoordinates_wire (s : ℕ) (x : Coefficients (K M) s) :
    List.ofFn (fun i => decide (coefficientCoordinates M s x i = 1)) =
      (List.ofFn (fun j => wire M (x j))).flatten := by
  simp only [wire_chart_field]
  rw [NativeKernelBranchImagesCore.flatten_product
    (fun p : Fin (s+1) × Fin e => decide (fieldCoordinates M (x p.1) p.2 = 1))]
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [Function.comp_apply, Equiv.symm_apply_apply, coefficientCoordinates_apply_prod]

theorem coefficientCoordinates_symm_single (s : ℕ) (j : Fin (s+1)) (i : Fin e) :
    (coefficientCoordinates M s).symm (Pi.single (finProdFinEquiv (j,i)) 1) =
      Pi.single j (residueDecode M (basisVector i)) := by
  apply (coefficientCoordinates M s).injective
  rw [LinearEquiv.apply_symm_apply]
  funext z
  obtain ⟨⟨l,k⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [coefficientCoordinates_apply_prod]
  classical
  by_cases hl : l = j
  · subst l
    rw [Pi.single_eq_same, ← fieldCoordinates_symm_single M, LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply, Equiv.apply_eq_iff_eq]
  · rw [Pi.single_eq_of_ne hl, map_zero]
    simp [Pi.single_apply, Equiv.apply_eq_iff_eq, hl]

theorem scalarRead_single (s : ℕ) (t : K M) (j : Fin (s+1)) (i : Fin e) :
    scalarRead s t ((coefficientCoordinates M s).symm (Pi.single (finProdFinEquiv (j,i)) 1)) =
      residueDecode M (basisVector i) * t^j.val := by
  rw [coefficientCoordinates_symm_single]
  change coefficientEval s t (Pi.single j (residueDecode M (basisVector i))) = _
  rw [coefficientEval_apply]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_mul]
  · simp

variable {N m : ℕ} {R : Type} [Fintype R] (V : Views N R) (s : ℕ)
variable (views : R → CoefficientView) (w : ∀ r, Witness V r (views r))
variable (hw : ∀ r, (views r).2.2.2.1.2.2.length = (views r).2.2.1.length)
variable (he : 0 < e)

local notation "C" => chart M V s views w hw he

theorem scalar_columns (a : AliceQuestion (K M) N m s) (b : BobFieldQuestion (K M) N m s)
    (t : K M) :
    let test : CombinedTest V (K M) m s := .inl (.inl (a,b,t))
    scalarMaps (((e,residueBoolWord M),wire M t),s) =
      (columns (leftCompare C test) (id : Fin ((s+1)*e) → _) (id : Fin e → _),
       columns (rightCompare C test) (id : Fin e → _) (id : Fin e → _)) := by
  change _ = (columns _ id id, columns (LinearMap.id : Bits (Fin e) →ₗ[Bit] _) id id)
  rw [scalarMaps_exact M he, columns_id,
    NativeKernelBranchImagesCore.flatten_product (fun p : Fin (s+1) × Fin e =>
      wire M (residueDecode M (basisVector p.2) * t^p.1.val))]
  congr 1
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [Function.comp_apply, Equiv.symm_apply_apply, wire_chart_field]
  apply congrArg List.ofFn
  funext l
  change decide (fieldCoordinates M (residueDecode M (basisVector i) * t^j.val) l = 1) =
    decide (fieldCoordinates M (scalarRead s t ((coefficientCoordinates M s).symm
      (Pi.single (finProdFinEquiv (j,i)) 1))) l = 1)
  rw [scalarRead_single]

theorem bit_columns (a : AliceQuestion (K M) N m s) (i : Fin N) (t : K M) :
    let test : CombinedTest V (K M) m s := .inl (.inr (a,i))
    bitMaps (((e,residueBoolWord M),wire M t),s) =
      (columns (leftCompare C test) (id : Fin ((s+1)*e) → _) oneBit,
       columns (rightCompare C test) oneBit oneBit) := by
  change _ = (columns _ id oneBit, columns (LinearMap.id : Bits Unit →ₗ[Bit] _) oneBit oneBit)
  rw [bitMaps_exact M he, columns_id_unit,
    NativeKernelBranchImagesCore.flatten_product (fun p : Fin (s+1) × Fin e =>
      [HaltingLCSKernelSampler.binaryRead (NativeConcreteKernel.lambda M he
        (residueDecode M (basisVector p.2) * (0 : K M)^p.1.val))])]
  congr 1
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  simp only [columns, oneBit, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  change decide (NativeConcreteKernel.lambda M he
      (residueDecode M (basisVector k) * (0 : K M)^j.val) = 1) =
    decide (NativeConcreteKernel.lambda M he (scalarRead s 0 ((coefficientCoordinates M s).symm
      (Pi.single (finProdFinEquiv (j,k)) 1))) = 1)
  rw [scalarRead_single]

theorem legal_columns (r : R) (j : Fin (views r).2.2.1.length) :
    let test : CombinedTest V (K M) m s := .inr ⟨r,Fin.cast (w r).size_eq j⟩
    (leftCols (basis (views r)) j.val, [[true]]) =
      (columns (leftCompare C test) (id : Fin (basis (views r)).length → _) oneBit,
       columns (rightCompare C test) oneBit oneBit) := by
  classical
  change _ = (columns _ id oneBit, columns (LinearMap.id : Bits Unit →ₗ[Bit] _) oneBit oneBit)
  rw [columns_id_unit]
  congr 1
  unfold leftCols
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext q
  simp only [columns, oneBit, List.ofFn_succ, List.ofFn_zero, id_eq, List.cons.injEq, and_true]
  change _ = decide (((legalCoordinates V (w r) (hw r)).symm (Pi.single q 1)).val
      (Fin.cast (w r).size_eq j) = 1)
  rw [legalCoordinates_symm_apply]
  change _ = decide (rowVec (basis (views r)).length (slot (basis (views r)) j.val) ⬝ᵥ
    Pi.single q 1 = 1)
  rw [dotProduct_single, mul_one, rowVec_getElem (by simp [slot])]
  simp [slot, bitValue]

/-- Metadata and both comparison matrices match the exact scalar packet. -/
theorem scalar_packet (a : AliceQuestion (K M) N m s) (b : BobFieldQuestion (K M) N m s)
    (t : K M) (ids : NativeCodeFourierTickets.Questions) (budget : ℕ)
    (mass : NativeRootMassArithmetic.Fraction) :
    let test : CombinedTest V (K M) m s := .inl (.inl (a,b,t))
    makePacket (ids,budget,(((e,residueBoolWord M),wire M t),s),false,mass) =
      (ids,(budget,e,(s+1)*e,e),
       (NativeCodePulledMasks.columns
        (numericMap (leftCompare C test) (Equiv.refl _) (Equiv.refl _)),
        NativeCodePulledMasks.columns
        (numericMap (rightCompare C test) (Equiv.refl _) (Equiv.refl _))),mass) := by
  dsimp only [makePacket, Bool.false_eq_true, ite_false]
  rw [scalar_columns M V s views w hw he a b t]
  let test : CombinedTest V (K M) m s := .inl (.inl (a,b,t))
  have hL := columns_numeric (leftCompare C test)
    (Equiv.refl (Fin ((s+1)*e))) (Equiv.refl (Fin e))
  have hR := columns_numeric (rightCompare C test)
    (Equiv.refl (Fin e)) (Equiv.refl (Fin e))
  exact congrArg (fun x => (ids,(budget,e,(s+1)*e,e),x,mass)) (congrArg₂ Prod.mk hL hR)

/-- Metadata and both comparison matrices match the exact bit-test packet. -/
theorem bit_packet (a : AliceQuestion (K M) N m s) (i : Fin N) (t : K M)
    (ids : NativeCodeFourierTickets.Questions) (budget : ℕ) (mass : NativeRootMassArithmetic.Fraction) :
    let test : CombinedTest V (K M) m s := .inl (.inr (a,i))
    makePacket (ids,budget,(((e,residueBoolWord M),wire M t),s),true,mass) =
      (ids,(budget,1,(s+1)*e,1),
       (NativeCodePulledMasks.columns (numericMap (leftCompare C test) (Equiv.refl _) oneEquiv),
        NativeCodePulledMasks.columns (numericMap (rightCompare C test) oneEquiv oneEquiv)),mass) := by
  dsimp only [makePacket, ite_true]
  rw [bit_columns M V s views w hw he a i t]
  let test : CombinedTest V (K M) m s := .inl (.inr (a,i))
  have hL := columns_numeric (leftCompare C test) (Equiv.refl (Fin ((s+1)*e))) oneEquiv
  have hR := columns_numeric (rightCompare C test) oneEquiv oneEquiv
  exact congrArg (fun x => (ids,(budget,1,(s+1)*e,1),x,mass)) (congrArg₂ Prod.mk hL hR)

/-- The short view packet reads the actual ordered occurrence, including
the original question IDs and the prescribed half-and-uniform mass. -/
theorem legal_packet (r : R) (j : Fin (views r).2.2.1.length) :
    let test : CombinedTest V (K M) m s := .inr ⟨r,Fin.cast (w r).size_eq j⟩
    let vis := views r
    let ids := (vis.2.1,vis.2.2.1.get j)
    let mass := vis.2.2.2.2
    viewPacket (computeView vis,ids.2,j.val) =
      (ids,(vis.1,1,(basis vis).length,1),
       (NativeCodePulledMasks.columns (numericMap (leftCompare C test) (Equiv.refl _) oneEquiv),
        NativeCodePulledMasks.columns (numericMap (rightCompare C test) oneEquiv oneEquiv)),
        (mass.1,mass.2 * (2 * vis.2.2.1.length))) := by
  dsimp only
  change (_,_,(leftCols (basis (views r)) j.val,[[true]]),_) = _
  rw [legal_columns M V s views w hw he r j]
  let test : CombinedTest V (K M) m s := .inr ⟨r,Fin.cast (w r).size_eq j⟩
  let vis := views r
  let mass := vis.2.2.2.2
  have hL := columns_numeric (leftCompare C test) (Equiv.refl (Fin (basis vis).length)) oneEquiv
  have hR := columns_numeric (rightCompare C test) oneEquiv oneEquiv
  exact congrArg (fun x => ((vis.2.1,vis.2.2.1.get j),(vis.1,1,(basis vis).length,1),x,
    (mass.1,mass.2 * (2 * vis.2.2.1.length)))) (congrArg₂ Prod.mk hL hR)

/-- Visible question serialization rekeys slots without changing the
matrix or its weight, so this uses the typed witness on the original
dense bit names rather than falsely treating Bob's wire IDs as bits. -/
theorem legal_packet_rekey (r : R) (j : Fin (views r).2.2.1.length)
    (alice : ℕ) (bob : ℕ → ℕ) :
    let test : CombinedTest V (K M) m s := .inr ⟨r,Fin.cast (w r).size_eq j⟩
    let vis := views r
    let ids := (alice,bob (vis.2.2.1.get j))
    let mass := vis.2.2.2.2
    viewPacket ((vis.1,alice,vis.2.2.1.map bob,basis vis,mass),ids.2,j.val) =
      (ids,(vis.1,1,(basis vis).length,1),
       (NativeCodePulledMasks.columns (numericMap (leftCompare C test) (Equiv.refl _) oneEquiv),
        NativeCodePulledMasks.columns (numericMap (rightCompare C test) oneEquiv oneEquiv)),
        (mass.1,mass.2 * (2 * vis.2.2.1.length))) := by
  dsimp only [viewPacket]
  rw [List.length_map, legal_columns M V s views w hw he r j]
  let test : CombinedTest V (K M) m s := .inr ⟨r,Fin.cast (w r).size_eq j⟩
  let vis := views r
  let mass := vis.2.2.2.2
  have hL := columns_numeric (leftCompare C test) (Equiv.refl (Fin (basis vis).length)) oneEquiv
  have hR := columns_numeric (rightCompare C test) oneEquiv oneEquiv
  exact congrArg (fun x => ((alice,bob (vis.2.2.1.get j)),(vis.1,1,(basis vis).length,1),x,
    (mass.1,mass.2 * (2 * vis.2.2.1.length)))) (congrArg₂ Prod.mk hL hR)

end
end HaltingLCS.NativeActualComparisonChart

#print axioms HaltingLCS.NativeActualComparisonChart.scalar_columns
#print axioms HaltingLCS.NativeActualComparisonChart.bit_columns
#print axioms HaltingLCS.NativeActualComparisonChart.legal_columns
#print axioms HaltingLCS.NativeActualComparisonChart.scalar_packet
#print axioms HaltingLCS.NativeActualComparisonChart.bit_packet
#print axioms HaltingLCS.NativeActualComparisonChart.legal_packet
#print axioms HaltingLCS.NativeActualComparisonChart.pulledMask_numeric

#print axioms HaltingLCS.NativeActualComparisonChart.legal_packet_rekey
