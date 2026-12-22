import EmitterIndices
import WireFieldSemantics
import ConcreteBaseLayout
import Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison
import Mathlib.Tactic

/-! The comparison-fiber questions and the literal numeric row names agree,
slot by slot and including the right-hand side. -/

namespace HaltingLCS.OrderedEmitNames

open ExplicitCompiler EmitterIndices CompactAffineCore CompactAffineTransport
open WireFieldSemantics WireSupportBridge ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting
open ComparisonRowSampling AffineGameReuse
open Matrix
open scoped BigOperators

abbrev TypedRow (M B k : ℕ) :=
  Row (Fin k → Fin M) (Fin k → Fin B) (ZMod 2) (2 * k) k

abbrev TypedKey (M B k : ℕ) :=
  Key (Fin k → Fin M) (Fin k → Fin B) (ZMod 2) (2 * k) k

def tupleCode {n N : ℕ} (x : Fin n → Fin N) : List Nat :=
  List.ofFn fun i => (x i).val

theorem tupleCode_injective {n N : ℕ} : Function.Injective (@tupleCode n N) := by
  intro x y h
  have hh : (fun i => (x i).val) = (fun i => (y i).val) := List.ofFn_injective h
  exact funext fun i => Fin.ext (congrFun hh i)

noncomputable def variableCode {M B k : ℕ} : TypedKey M B k → Name
  | .inl (x, h) => .x (tupleCode x) ((maskEquiv (2 * k)).symm h).val
  | .inr (.inl (x, h)) => .d (tupleCode x) ((maskEquiv (2 * k)).symm h).val
  | .inr (.inr (y, s)) => .y (tupleCode y) ((maskEquiv k).symm s).val

theorem variableCode_injective {M B k : ℕ} :
    Function.Injective (@variableCode M B k) := by
  intro a b h
  rcases a with ⟨x, h₁⟩ | (⟨x, h₁⟩ | ⟨x, h₁⟩) <;>
    rcases b with ⟨y, h₂⟩ | (⟨y, h₂⟩ | ⟨y, h₂⟩) <;>
    simp only [variableCode, reduceCtorEq, Name.x.injEq, Name.d.injEq, Name.y.injEq] at h
  all_goals
    obtain ⟨hx, hm⟩ := h
    have ht := tupleCode_injective hx
    have he := (maskEquiv _).symm.injective (Fin.ext hm)
    subst y
    subst h₂
    rfl

variable (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows)
variable [Nonempty (Fin rows.size)] {k : ℕ}

def xOf (a : InputIndex rows k) : Fin k → Fin rows.size :=
  fun i => rowIndex (by decide : 0 < 3) (a.1 i)

def sOf (a : InputIndex rows k) : Fin k → Fin 3 :=
  fun i => slotIndex (by decide : 0 < 3) (a.1 i)

def yOf (a : InputIndex rows k) : Fin k → Fin B :=
  fun i => varAt rows B hfit (xOf rows a i) (sOf rows a i)

noncomputable def typedRow (a : InputIndex rows k) : TypedRow rows.size B k :=
  ((xOf rows a, yOf rows B hfit a), maskEquiv (2 * k) a.2.1, maskEquiv k a.2.2)

noncomputable def typedL (k : ℕ) :
    (Fin k → Fin rows.size) → (Fin k → Fin B) → Matrix (Fin k) (Fin (2 * k)) (ZMod 2) :=
  paddedLinear (RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k)

theorem left_name (a : InputIndex rows k) :
    variableCode (name (typedL rows B hfit hsort k) (typedRow rows B hfit a) 0) =
      (comparisonRow rows (incidenceList a.1) a.2.1.val a.2.2.val).a := by
  simp [variableCode, name, typedRow, comparisonRow, tupleCode, incidenceList,
    List.map_ofFn, Function.comp_def, xOf, rowIndex]

theorem right_name (a : InputIndex rows k) :
    variableCode (name (typedL rows B hfit hsort k) (typedRow rows B hfit a) 2) =
      (comparisonRow rows (incidenceList a.1) a.2.1.val a.2.2.val).c := by
  simp [variableCode, name, typedRow, comparisonRow, tupleCode, incidenceList,
    List.map_ofFn, Function.comp_def, yOf, xOf, sOf, rowIndex, slotIndex, varAt]

omit [Nonempty (Fin rows.size)] in
theorem typed_row_supported (a : InputIndex rows k) :
    ∀ i, (typedRow rows B hfit a).1.2 i ∈
      (layout rows B hfit hsort).support ((typedRow rows B hfit a).1.1 i) := by
  intro i
  rw [show (typedRow rows B hfit a).1.2 i =
      slot (layout rows B hfit hsort) (layout_width rows B hfit hsort)
        (xOf rows a i) (sOf rows a i) from (slot_eq_varAt rows B hfit hsort _ _).symm]
  exact slot_mem _ _ _ _

omit [Nonempty (Fin rows.size)] in
theorem yOf_slots (a : InputIndex rows k) :
    yOf rows B hfit a = fun i =>
      slot (layout rows B hfit hsort) (layout_width rows B hfit hsort)
        (xOf rows a i) (sOf rows a i) := by
  funext i
  exact (slot_eq_varAt rows B hfit hsort _ _).symm

theorem typedL_block_coefficient (a : InputIndex rows k) (c i : Fin k) (j : Fin 2) :
    typedL rows B hfit hsort k (xOf rows a) (yOf rows B hfit a) c (flatten i j) =
      if i = c then coefficient ((a.1 c).val % 3) j.val else 0 := by
  let D := layout rows B hfit hsort
  let hd := layout_width rows B hfit hsort
  let xs := xOf rows a
  change paddedLinear (F := ZMod 2) (RepeatedAffineData.data (BaseAffineData.data D) k)
    xs (yOf rows B hfit a) c (flatten i j) = _
  rw [HaltingLCSBinaryComparison.paddedLinear_eq_of_uniform_width _ (repeated_width_eq D hd k)]
  have hj : Fin.cast (repeated_width_eq D hd k xs).symm (flatten i j) =
      flatColumn D hd xs i j := by
    apply Fin.ext
    change 2 * i.val + j.val = _
    rw [flatColumn_index]
  rw [hj, yOf_slots rows B hfit hsort]
  rw [repeated_linear_at_slot]
  simp [coefficient, sOf, slotIndex, intoTriple, Fin.ext_iff]

theorem transpose_shift (a : InputIndex rows k) :
    (typedL rows B hfit hsort k (xOf rows a) (yOf rows B hfit a)).transpose.mulVec
      (maskEquiv k a.2.2) =
      wireBits (2 * k) (transposeMask (incidenceList a.1) a.2.2.val) := by
  funext j
  let i := rowIndex (by decide : 0 < 2) j
  let u := slotIndex (by decide : 0 < 2) j
  have hj : flatten i u = j := flatten_rowIndex_slotIndex (by decide) j
  rw [← hj]
  change (∑ c : Fin k, typedL rows B hfit hsort k (xOf rows a) (yOf rows B hfit a)
    c (flatten i u) * wireBits k a.2.2.val c) = _
  simp_rw [typedL_block_coefficient]
  rw [Finset.sum_eq_single i]
  · have hi : (incidenceList a.1).length = k := List.length_ofFn
    let ii := Fin.cast hi.symm i
    have hget : (incidenceList a.1)[ii.val]'ii.isLt = (a.1 i).val := by
      simp only [incidenceList, List.getElem_ofFn]
      exact congrArg (fun t => (a.1 t).val) (Fin.ext rfl)
    have h := wireTranspose_at (incidenceList a.1) a.2.2.val ii u
    rw [hget] at h
    rw [ite_eq_left (show i = i from rfl)]
    exact h.symm
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem typed_rhs (a : InputIndex rows k) :
    ComparisonFiberGame.rhs
        (RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k)
        (1 : ZMod 2) (typedRow rows B hfit a) =
      (comparisonRow rows (incidenceList a.1) a.2.1.val a.2.2.val).rhs := by
  rw [HaltingLCSBinaryComparison.rhs_eq_binary_dot]
  change decide ((∑ i : Fin k,
    (RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k).offset
      (xOf rows a) (yOf rows B hfit a) i * wireBits k a.2.2.val i) ≠ 0) =
    offsetParity rows (incidenceList a.1) a.2.2.val
  rw [wireRhs_eq_dot]
  have hi : (incidenceList a.1).length = k := List.length_ofFn
  have he :
      (∑ i : Fin k,
        (RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k).offset
          (xOf rows a) (yOf rows B hfit a) i * wireBits k a.2.2.val i) =
      ∑ i : Fin (incidenceList a.1).length, offsetCoefficient rows (incidenceList a.1)[i.val] *
        wireBits (incidenceList a.1).length a.2.2.val i := by
    apply Fintype.sum_equiv (finCongr hi.symm)
    intro i
    rw [yOf_slots rows B hfit hsort, repeated_offset_at_slot]
    let ii := (finCongr hi.symm) i
    have hget : (incidenceList a.1)[ii.val]'ii.isLt = (a.1 i).val := by
      simp only [incidenceList, List.getElem_ofFn]
      exact congrArg (fun t => (a.1 t).val) (Fin.ext rfl)
    change _ = offsetCoefficient rows ((incidenceList a.1)[ii.val]'ii.isLt) *
      wireBits (incidenceList a.1).length a.2.2.val ii
    rw [hget]
    have hb : (a.1 i).val / 3 < rows.size := (rowIndex (by decide : 0 < 3) (a.1 i)).isLt
    have hv : ii.val = i.val := rfl
    simp [wireBits, offsetCoefficient, sOf, slotIndex, layout, xOf, rowIndex,
      Fin.ext_iff, hv, hb]
  rw [he]

theorem middle_name (a : InputIndex rows k) :
    variableCode (name (typedL rows B hfit hsort k) (typedRow rows B hfit a) 1) =
      (comparisonRow rows (incidenceList a.1) a.2.1.val a.2.2.val).b := by
  let n : Fin (2 ^ (2 * k)) :=
    ⟨a.2.1.val.xor (transposeMask (incidenceList a.1) a.2.2.val),
      comparisonRow_masks (by simp [incidenceList]) a.2.1.isLt⟩
  have hn : (maskEquiv (2 * k)).symm
        (maskEquiv (2 * k) a.2.1 +
          (typedL rows B hfit hsort k (xOf rows a) (yOf rows B hfit a)).transpose.mulVec
            (maskEquiv k a.2.2)) = n := by
    rw [Equiv.symm_apply_eq, transpose_shift]
    funext j
    exact (wireBits_xor (2 * k) a.2.1.val (transposeMask (incidenceList a.1) a.2.2.val) j).symm
  change Name.d (tupleCode (xOf rows a)) ((maskEquiv (2 * k)).symm
      (maskEquiv (2 * k) a.2.1 +
        (typedL rows B hfit hsort k (xOf rows a) (yOf rows B hfit a)).transpose.mulVec
          (maskEquiv k a.2.2))).val = _
  rw [hn]
  simp [comparisonRow, tupleCode, incidenceList, List.map_ofFn, Function.comp_def, xOf, rowIndex, n]

omit [Nonempty (Fin rows.size)] in
include hsort in
theorem typedRow_injective : Function.Injective (typedRow rows B hfit (k := k)) := by
  intro a b h
  have hx : xOf rows a = xOf rows b := congrArg (fun r : TypedRow rows.size B k => r.1.1) h
  have hy : yOf rows B hfit a = yOf rows B hfit b := congrArg (fun r : TypedRow rows.size B k => r.1.2) h
  have hh : a.2.1 = b.2.1 := (maskEquiv (2 * k)).injective
    (congrArg (fun r : TypedRow rows.size B k => r.2.1) h)
  have hs : a.2.2 = b.2.2 := (maskEquiv k).injective
    (congrArg (fun r : TypedRow rows.size B k => r.2.2) h)
  refine Prod.ext (funext fun i => ?_) (Prod.ext hh hs)
  have hx' := congrFun hx i
  have hy' := congrFun hy i
  change varAt rows B hfit (xOf rows a i) (sOf rows a i) =
    varAt rows B hfit (xOf rows b i) (sOf rows b i) at hy'
  rw [← hx'] at hy'
  have hs' := (varAt_strictMono rows B hfit hsort (xOf rows a i)).injective hy'
  have h1 : flatten (xOf rows a i) (sOf rows a i) = a.1 i :=
    flatten_rowIndex_slotIndex (by decide) _
  have h2 : flatten (xOf rows b i) (sOf rows b i) = b.1 i :=
    flatten_rowIndex_slotIndex (by decide) _
  rw [← h1, ← h2, hx', hs']

omit [Nonempty (Fin rows.size)] in
theorem typedRow_surj_on_support (r : TypedRow rows.size B k)
    (hr : ∀ i, r.1.2 i ∈ (layout rows B hfit hsort).support (r.1.1 i)) :
    ∃ a : InputIndex rows k, typedRow rows B hfit a = r := by
  classical
  let D := layout rows B hfit hsort
  let hd := layout_width rows B hfit hsort
  choose s hs using fun i => (unique_slot_of_supported D hd (r.1.1 i) (hr i)).exists
  let a : InputIndex rows k :=
    ((fun i => flatten (r.1.1 i) (s i)), (maskEquiv (2 * k)).symm r.2.1, (maskEquiv k).symm r.2.2)
  have hx : xOf rows a = r.1.1 := funext fun i => rowIndex_flatten (by decide) _ _
  have hy : yOf rows B hfit a = r.1.2 := by
    rw [yOf_slots rows B hfit hsort, hx]
    funext i
    change slot D hd (r.1.1 i) (slotIndex (by decide) (flatten (r.1.1 i) (s i))) = _
    rw [slotIndex_flatten]
    exact hs i
  refine ⟨a, Prod.ext (Prod.ext hx hy) (Prod.ext ?_ ?_)⟩
  · exact Equiv.apply_symm_apply (maskEquiv (2 * k)) _
  · exact Equiv.apply_symm_apply (maskEquiv k) _

end HaltingLCS.OrderedEmitNames

#print axioms HaltingLCS.OrderedEmitNames.variableCode_injective
#print axioms HaltingLCS.OrderedEmitNames.left_name
#print axioms HaltingLCS.OrderedEmitNames.right_name
#print axioms HaltingLCS.OrderedEmitNames.typed_row_supported
#print axioms HaltingLCS.OrderedEmitNames.typedL_block_coefficient
#print axioms HaltingLCS.OrderedEmitNames.transpose_shift
#print axioms HaltingLCS.OrderedEmitNames.typed_rhs
#print axioms HaltingLCS.OrderedEmitNames.middle_name
#print axioms HaltingLCS.OrderedEmitNames.typedRow_injective
#print axioms HaltingLCS.OrderedEmitNames.typedRow_surj_on_support
