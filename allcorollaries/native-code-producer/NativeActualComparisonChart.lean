import NativeGeneralComparison
import NativeOrderedViewFidelity
import NativeLegalCoordinates
import NativeConcreteKernel

/-! Actual residue and legal answer charts for the executable comparison
packets. The legal chart is the coordinate inverse of the ordered basis
computed by the packet producer, including when this basis is empty. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600

namespace HaltingLCS.NativeActualComparisonChart

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSCodeView
open CVYBase (Bits bitCoordinates)
open NativeCoefficientRows NativeBinarySelection NativeLegalCoordinates
open NativeLegalViewPackets
open NativeOrderedViewFidelity (Witness)
open NativeConcreteKernel (K wire)
open NativeGeneralComparison
open ProjectionPCPFieldBitNativeCodec
open Tuple
open scoped BigOperators

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

section Legal

variable {N : ℕ} {R : Type} [Fintype R] (V : Views N R)
variable {r : R} {v : CoefficientView} (w : Witness V r v)

abbrev basis (v : CoefficientView) : List Row := (computeView v).2.2.2.1

private theorem basis_width (v : CoefficientView) (h : v.2.2.2.1.2.2.length = v.2.2.1.length)
    (b : Row) (hb : b ∈ basis v) : b.length = v.2.2.1.length := by
  let x := v.2.2.2.1
  have hw := (scan_bounded x.2.2.length (NativeLegalLinearImage.mappedRows x)).2.2.2 b hb
  exact hw.trans h

private theorem basis_independent (v : CoefficientView) (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    LinearIndependent Bit (rowFamily v.2.2.1.length (basis v)) := by
  change LinearIndependent Bit (rowFamily v.2.2.1.length (NativeLegalLinearImage.imageBasis v.2.2.2.1))
  rw [← h]
  exact NativeLegalLinearImage.imageBasis_independent _

private theorem range_basis (v : CoefficientView) (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    LinearMap.range (linearAnswer (basis v) v.2.2.1.length) =
      rowSpace v.2.2.1.length (basis v) := by
  ext u
  rw [LinearMap.mem_range, rowSpace, rowSet_eq_range, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [linearAnswer_as_sum _ _ (basis_width v h)]

private def answer (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    Bits (Fin (basis v).length) →ₗ[Bit] V.legal r :=
  ((LinearMap.pi fun j : Fin (V.width r) => LinearMap.proj (Fin.cast w.size_eq.symm j)).comp
    (linearAnswer (basis v) v.2.2.1.length)).codRestrict _ (fun x => by
      have hm := LinearMap.mem_range_self (linearAnswer (basis v) v.2.2.1.length) x
      rw [range_basis v h, w.exactRange] at hm
      exact hm)

private theorem answer_bijective (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    Function.Bijective (answer V w h) := by
  constructor
  · intro x y he
    have eqv := congrArg Subtype.val he
    apply linearAnswer_injective (basis v) _ (basis_width v h) (basis_independent v h)
    funext j
    have hj := congrFun eqv (Fin.cast w.size_eq j)
    change linearAnswer (basis v) v.2.2.1.length x (Fin.cast w.size_eq.symm (Fin.cast w.size_eq j)) =
      linearAnswer (basis v) v.2.2.1.length y (Fin.cast w.size_eq.symm (Fin.cast w.size_eq j)) at hj
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj
  · intro y
    let u : Bits (Fin v.2.2.1.length) := fun i => y.val (Fin.cast w.size_eq i)
    have hu : u ∈ rowSpace v.2.2.1.length (basis v) := by
      rw [w.exactRange]
      change (fun j => u (Fin.cast w.size_eq.symm j)) ∈ V.legal r
      have e : (fun j => u (Fin.cast w.size_eq.symm j)) = y.val := by
        funext j
        simp [u]
      exact e.symm ▸ y.property
    rw [← range_basis v h, LinearMap.mem_range] at hu
    obtain ⟨x,hx⟩ := hu
    refine ⟨x, Subtype.ext ?_⟩
    funext j
    change linearAnswer (basis v) v.2.2.1.length x (Fin.cast w.size_eq.symm j) = y.val j
    simp [hx, u]

/-- Coordinates in the actual emitted legal basis, in its program order. -/
def legalCoordinates (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    V.legal r ≃ₗ[Bit] Bits (Fin (basis v).length) :=
  (LinearEquiv.ofBijective (answer V w h) (answer_bijective V w h)).symm

theorem legalCoordinates_symm_apply (h : v.2.2.2.1.2.2.length = v.2.2.1.length)
    (x : Bits (Fin (basis v).length)) (j : Fin v.2.2.1.length) :
    ((legalCoordinates V w h).symm x).val (Fin.cast w.size_eq j) =
      linearAnswer (basis v) v.2.2.1.length x j := by
  change linearAnswer (basis v) v.2.2.1.length x (Fin.cast w.size_eq.symm (Fin.cast w.size_eq j)) = _
  simp

theorem legalCoordinates_wire (h : v.2.2.2.1.2.2.length = v.2.2.1.length)
    (u : V.legal r) (xs : Row) (hx : xs.length = v.2.2.1.length)
    (hu : ∀ j : Fin v.2.2.1.length, rowVec v.2.2.1.length xs j = u.val (Fin.cast w.size_eq j)) :
    let out := NativeLegalCoordinates.coordinates (basis v, xs)
    out.length = (basis v).length ∧
      rowVec (basis v).length out = legalCoordinates V w h u := by
  let y := legalCoordinates V w h u
  have he : linearAnswer (basis v) v.2.2.1.length y = rowVec v.2.2.1.length xs := by
    funext j
    rw [← legalCoordinates_symm_apply V w h, LinearEquiv.symm_apply_apply, hu]
  have hw : rowVec xs.length xs ∈ LinearMap.range (linearAnswer (basis v) xs.length) := by
    rw [hx]
    exact ⟨y, he⟩
  have h' := NativeLegalCoordinates.coordinates_exact (basis v, xs) hw
  change (NativeLegalCoordinates.coordinates (basis v, xs)).length = (basis v).length ∧
    linearAnswer (basis v) xs.length (rowVec (basis v).length (NativeLegalCoordinates.coordinates
      (basis v, xs))) = rowVec xs.length xs at h'
  rw [hx] at h'
  exact ⟨h'.1, linearAnswer_injective (basis v) _ (basis_width v h)
    (basis_independent v h) (h'.2.trans he.symm)⟩

/-- The actual emitted legal dual coordinates, as a Boolean wire word. -/
theorem legalCoordinates_boolWire (h : v.2.2.2.1.2.2.length = v.2.2.1.length)
    (u : V.legal r) (xs : Row) (hx : xs.length = v.2.2.1.length)
    (hu : ∀ j : Fin v.2.2.1.length, rowVec v.2.2.1.length xs j = u.val (Fin.cast w.size_eq j)) :
    NativeLegalCoordinates.coordinates (basis v, xs) =
      List.ofFn (fun i => decide (legalCoordinates V w h u i = 1)) := by
  let out := NativeLegalCoordinates.coordinates (basis v, xs)
  obtain ⟨hlen,he⟩ := legalCoordinates_wire V w h u xs hx hu
  change out = _
  apply List.ext_getElem (by simpa only [List.length_ofFn, out] using hlen)
  intro j hj hj'
  let k : Fin (basis v).length := ⟨j, hlen ▸ hj⟩
  have hk := congrFun (show rowVec (basis v).length out = legalCoordinates V w h u from he) k
  rw [rowVec_getElem (show out.length = (basis v).length from hlen)] at hk
  rw [List.getElem_ofFn]
  change out[j] = decide (legalCoordinates V w h u k = 1)
  rw [← hk]
  cases out[j] <;> decide

end Legal

section Chart

variable {e : ℕ} (M : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = e)]

/-- The actual power-residue coordinates, with the constant coefficient at zero. -/
def fieldCoordinates : K M ≃ₗ[Bit] Bits (Fin e) :=
  coefficientBasis M Fact.out Fact.out

/-- Coefficient degree is the major index. Each contiguous block stores one
field element in increasing residue-coordinate order. -/
def coefficientCoordinates (s : ℕ) : Coefficients (K M) s ≃ₗ[Bit] Bits (Fin ((s+1)*e)) :=
  (LinearEquiv.piCongrRight (fun _ : Fin (s+1) => fieldCoordinates M)).trans
    ((LinearEquiv.curry Bit Bit (Fin (s+1)) (Fin e)).symm.trans
      (LinearEquiv.funCongrLeft Bit Bit finProdFinEquiv.symm))

variable {N : ℕ} {R : Type} [Fintype R] (V : Views N R) (s : ℕ)
variable (views : R → CoefficientView) (w : ∀ r, Witness V r (views r))
variable (hw : ∀ r, (views r).2.2.2.1.2.2.length = (views r).2.2.1.length)

def chart (he : 0 < e) : Chart (K M) s V where
  fieldWidth := e
  coeffWidth := (s+1)*e
  legalWidth r := (basis (views r)).length
  field := fieldCoordinates M
  coeff := coefficientCoordinates M s
  legal r := legalCoordinates V (w r) (hw r)
  lambda := NativeConcreteKernel.lambda M he

theorem chart_lambda_one (he : 0 < e) : (chart M V s views w hw he).lambda 1 = 1 :=
  NativeConcreteKernel.lambda_one M he

end Chart

end
end HaltingLCS.NativeActualComparisonChart

#print axioms HaltingLCS.NativeActualComparisonChart.legalCoordinates_wire
#print axioms HaltingLCS.NativeActualComparisonChart.chart_lambda_one

#print axioms HaltingLCS.NativeActualComparisonChart.legalCoordinates_boolWire
