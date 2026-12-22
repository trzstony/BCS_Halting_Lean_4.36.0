import NativeKernelOrderedDraws
import NativeKernelCanonicalEmission
import NativeKernelEmittedWidths
import NativeKernelNestedViews

/-! One arithmetic kernel table with all of its actual occurrence indices
and legal answers. This interface is instantiated both for the original
checks and for each of the real inner check matrices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeKernelCanonicalTable

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY CVY.Weighted Tuple
open HaltingLCSKernelSampler HaltingLCSCodeView
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalEmission
open HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeKernelEmittedBranchFidelity (emitted)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeOrderedViewFidelity (Witness)
open ProjectionPCPFieldBitNativeCodec

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row) (budget : ℕ) (μs : Fin n → Fraction)
local notation "k" => fieldWidth (kernelTarget n)
local notation "m" => Chosen.gridDimension n
local notation "M" => S.modulus
local notation "F" => K M
local notation "R" => Query F (Pt F (m+m)) ((m+m)+1) n

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

def nth (i : Fin (layerCount n)) : CoefficientView :=
  emitted S mat budget i.val (occurrence S μs (ordinal S i)).2 (ordinal S i)

private theorem zipIdx_ofFn {A : Type} {w : ℕ} (f : Fin w → A) :
    (List.ofFn f).zipIdx = List.ofFn (fun i => (f i,i.val)) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add]

private theorem product_fst_eq {A B : Type} (p : A × B) (a : A) (h : p.1 = a) :
    p = (a,p.2) :=
  Prod.ext h rfl

attribute [local irreducible] NativeKernelViews.view occurrence ordinal

theorem exactTable :
    NativeKernelViews.table ((budget,n,mat),List.ofFn μs) = List.ofFn (nth S mat budget μs) := by
  unfold NativeKernelViews.table
  rw [draws_exact S,zipIdx_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, nth, emitted, NativeKernelEmittedBranchFidelity.raw]
  let q := ordinal S i
  let o : NativeKernelDraws.Occurrence := occurrence S μs q
  have ho : o.1 = NativeKernelDrawFaithful.expose S q := occurrence_draw S μs q
  exact congrArg (fun z : NativeKernelDraws.Occurrence =>
    NativeKernelViews.view ((budget,n,mat),z,i.val)) (product_fst_eq o _ ho)

attribute [local semireducible] NativeKernelViews.view
attribute [local irreducible] nth

theorem nth_witness (i : Fin (layerCount n)) :
    Witness (V S mat) (ordinal S i) (nth S mat budget μs i) := by
  unfold nth
  exact witness S mat budget i.val (occurrence S μs (ordinal S i)).2 (ordinal S i)

theorem nth_readoutWidth (i : Fin (layerCount n)) :
    (nth S mat budget μs i).2.2.2.1.2.2.length = (nth S mat budget μs i).2.2.1.length := by
  unfold nth emitted NativeKernelViews.view
  split_ifs <;> exact NativeKernelEmittedWidths.makeView_readout_width _ _

theorem nth_innerLegal (i : Fin (layerCount n)) :
    NativeBinaryNullspace.equations (nth S mat budget μs i).2.2.1.length
      (NativeNestedKernelInput.innerData (nth S mat budget μs i)).2.2.1 =
      ((V S mat).legal (ordinal S i)).comap
        (LinearMap.pi fun j : Fin ((V S mat).width (ordinal S i)) =>
          LinearMap.proj (Fin.cast (nth_witness S mat budget μs i).size_eq.symm j)) := by
  rw [NativeNestedKernelInput.innerData_legal _ (nth_readoutWidth S mat budget μs i).symm]
  exact (nth_witness S mat budget μs i).exactRange

theorem nth_size (i : Fin (layerCount n)) :
    0 < (nth S mat budget μs i).2.2.1.length := by
  rw [(nth_witness S mat budget μs i).size_eq]
  exact (V S mat).positive (ordinal S i)

theorem nameCount_exact :
    NativeKernelNestedViews.globalCount n = Fintype.card (Name F F n ((m+m)+1)) := by
  have hc := Fintype.card_congr (NativeConcreteViewLabels.rawNameEquiv M n ((m+m)+1))
  rw [Fintype.card_fin] at hc
  rw [hc,NativeKernelNestedViews.globalCount,NativeKernelNestedViews.auxWidth]
  congr 1
  change 2 ^ (k * (m+m+2)) = (2^k)^((m+m)+1) * 2^k
  rw [← pow_succ,← pow_mul]

private def castViews {a b : ℕ} {Q : Type} (h : a = b) (X : Views a Q) :
    Views b Q where
  width := X.width
  positive := X.positive
  index := fun q j => Fin.cast h (X.index q j)
  legal := X.legal

private theorem castWitness {a b : ℕ} {Q : Type} (h : a = b) (X : Views a Q)
    {q : Q} {v : CoefficientView} (H : Witness X q v) : Witness (castViews h X) q v :=
  ⟨H.size_eq, H.exactIndex, H.exactRange⟩

/-- The single-kernel model is transported to the literal allocator size
by a cast which preserves every numeral. -/
def numericViews : Views (NativeKernelNestedViews.globalCount n) R :=
  castViews (nameCount_exact S).symm (V S mat)

theorem nth_numericWitness (i : Fin (layerCount n)) :
    Witness (numericViews S mat) (ordinal S i) (nth S mat budget μs i) :=
  castWitness (nameCount_exact S).symm (V S mat) (nth_witness S mat budget μs i)

def numericInput (i : Fin n) : Fin (NativeKernelNestedViews.globalCount n) :=
  Fin.cast (nameCount_exact S).symm (NativeConcreteViewLabels.nameEquiv M n ((m+m)+1) (.inl i))

theorem numericInput_val (i : Fin n) : (numericInput S i).val = i.val := rfl

theorem numericRobust (hmat : mat.length ≤ n) (μ : PMF (Fin n)) :
    Robust (numericViews S mat) (HaltingLCSKernelSampler.law (by omega) μ)
      (NativeBinaryNullspace.equations n mat) μ (numericInput S) concreteConstant := by
  intro table
  exact NativeConcreteViewLaw.actualRobust M n mat (fieldWidth_pos _) (exact_room S) hmat μ
    (table ∘ Fin.cast (nameCount_exact S).symm)

def numericHonest : Word n →ₗ[Bit] Word (NativeKernelNestedViews.globalCount n) :=
  (LinearMap.pi fun j =>
    LinearMap.proj ((NativeConcreteViewLaw.globalPerm M n).symm
      (Fin.cast (nameCount_exact S) j))).comp (actual S mat).honestTable

theorem numericHonest_input (x : Word n) (i : Fin n) :
    numericHonest S mat x (numericInput S i) = x i := by
  change (actual S mat).honestTable x ((NativeConcreteViewLaw.globalPerm M n).symm
    (Fin.cast (nameCount_exact S)
      (Fin.cast (nameCount_exact S).symm (NativeConcreteViewLabels.nameEquiv M n ((m+m)+1) (.inl i))))) = _
  rw [Fin.cast_cast,Fin.cast_eq_self]
  have hi := congrFun (NativeConcreteViewLaw.canonicalInput M n mat
    (fieldWidth_pos _) (exact_room S)) i
  rw [← hi]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  exact HaltingLCSKernelSampler.honestTable_input (actual S mat) x i

theorem numericHonest_legal (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (x : Word n) (hx : x ∈ NativeBinaryNullspace.equations n mat) (q : R) :
    restrict (numericViews S mat) q (numericHonest S mat x) ∈ (numericViews S mat).legal q := by
  have he : restrict (numericViews S mat) q (numericHonest S mat x) =
      restrict (V S mat) q ((actual S mat).honestTable x ∘ (NativeConcreteViewLaw.globalPerm M n).symm) := by
    funext j
    change (actual S mat).honestTable x ((NativeConcreteViewLaw.globalPerm M n).symm
      (Fin.cast (nameCount_exact S) (Fin.cast (nameCount_exact S).symm ((V S mat).index q j)))) = _
    simp only [Fin.cast_cast,Fin.cast_eq_self,restrict,Function.comp_apply]
  rw [he]
  exact NativeConcreteViewLaw.actualHonest M n mat (fieldWidth_pos _) (exact_room S) hmat μ x hx q

private def pullViews {a : ℕ} {Q I : Type} (f : I → Q) (X : Views a Q) :
    Views a I where
  width i := X.width (f i)
  positive i := X.positive (f i)
  index i := X.index (f i)
  legal i := X.legal (f i)

private theorem pullWitness {a : ℕ} {Q I : Type} (f : I → Q) (X : Views a Q)
    {i : I} {v : CoefficientView} (H : Witness X (f i) v) : Witness (pullViews f X) i v :=
  ⟨H.size_eq, H.exactIndex, H.exactRange⟩

private theorem pull_expect {a : ℕ} {Q I : Type} [Fintype Q] [Fintype I]
    (e : I ≃ Q) (X : Views a Q) (p : PMF Q) (w : Word a) :
    bitRealExpect (p.map e.symm)
      (fun i => viewDistance (pullViews e X) i (restrict (pullViews e X) i w)) =
    bitRealExpect p (fun q => viewDistance X q (restrict X q w)) := by
  rw [bitRealExpect_map]
  apply congrArg (bitRealExpect p)
  funext q
  change viewDistance X (e (e.symm q)) (restrict X (e (e.symm q)) w) = _
  rw [e.apply_symm_apply]

def indexedViews : Views (NativeKernelNestedViews.globalCount n) (Fin (layerCount n)) :=
  pullViews (ordinal S) (numericViews S mat)

def indexedLaw (μ : PMF (Fin n)) : PMF (Fin (layerCount n)) :=
  (HaltingLCSKernelSampler.law (by omega) μ : PMF R).map (ordinal S).symm

theorem indexedWitness (i : Fin (layerCount n)) :
    Witness (indexedViews S mat) i (nth S mat budget μs i) :=
  pullWitness (ordinal S) (numericViews S mat) (nth_numericWitness S mat budget μs i)

theorem indexedRobust (hmat : mat.length ≤ n) (μ : PMF (Fin n)) :
    Robust (indexedViews S mat) (indexedLaw S μ)
      (NativeBinaryNullspace.equations n mat) μ (numericInput S) concreteConstant := by
  intro table
  have H := pull_expect (ordinal S) (numericViews S mat)
    (HaltingLCSKernelSampler.law (by omega) μ : PMF R) table
  have G := numericRobust S mat hmat μ table
  exact G.trans_eq (congrArg (fun x : ℝ => concreteConstant * x) H.symm)

theorem uniform_eq (w : ℕ) :
    NativeKernelNestedViews.uniform w = List.ofFn (fun _ : Fin w => ((1,w) : Fraction)) := by
  rw [NativeKernelNestedViews.uniform,List.ofFn_const]

private theorem inner_admitted (v : CoefficientView) :
    let c := (NativeKernelNestedViews.inputFor v).1
    let l := v.2.2.1.length
    c.2.1 = l ∧ c.2.2.length ≤ l ∧
      (NativeKernelNestedViews.inputFor v).2 = NativeKernelNestedViews.uniform l :=
  ⟨rfl,NativeNestedKernelInput.innerData_rows v,rfl⟩

theorem nth_inner_admitted (i : Fin (layerCount n)) :
    let c := (NativeKernelNestedViews.inputFor (nth S mat budget μs i)).1
    let l := (nth S mat budget μs i).2.2.1.length
    c.2.1 = l ∧ c.2.2.length ≤ l ∧
      (NativeKernelNestedViews.inputFor (nth S mat budget μs i)).2 = NativeKernelNestedViews.uniform l :=
  inner_admitted (nth S mat budget μs i)

end
end HaltingLCS.NativeKernelCanonicalTable

#print axioms HaltingLCS.NativeKernelCanonicalTable.exactTable
#print axioms HaltingLCS.NativeKernelCanonicalTable.nth_innerLegal
