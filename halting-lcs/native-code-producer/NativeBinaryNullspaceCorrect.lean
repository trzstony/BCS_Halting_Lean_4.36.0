import NativeBinaryNullspace
import NativeBinarySelectionCorrect
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Pi

/-! Correctness of the native binary nullspace basis used to compute legal
answer spaces, via a projection which clears pivot equations in reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeBinaryNullspace

open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open Cslib.BitString (listDot listSingle listSingles)
open scoped BigOperators

private theorem bitValue_and (a b : Bool) : bitValue (a && b) = bitValue a * bitValue b := by
  cases a <;> cases b <;> decide

private theorem foldValue (xs : List Bool) (b : Bool) :
    bitValue (xs.foldl Bool.xor b) = bitValue b + (xs.map bitValue).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, bitValue_xor, List.map_cons, List.sum_cons, add_assoc]

theorem rowDot {n : ℕ} {r s : Row} (hr : r.length = n) (hs : s.length = n) :
    bitValue (listDot r s) = rowVec n r ⬝ᵥ rowVec n s := by
  unfold listDot
  rw [foldValue, bitValue_false, zero_add, dotProduct, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [List.length_zipWith, hr, hs]
  · intro i hi hj
    rw [List.getElem_map, List.getElem_zipWith, List.getElem_ofFn, bitValue_and]
    rw [rowVec_getElem hr, rowVec_getElem hs]

theorem rowSingle {n j : ℕ} (hj : j < n) :
    rowVec n (listSingle n j) = Pi.single (⟨j,hj⟩ : Fin n) 1 := by
  funext i
  rw [rowVec_getElem (by simp [listSingle])]
  simp only [listSingle, List.getElem_map, List.getElem_range, Pi.single_apply, Fin.ext_iff]
  by_cases h : j = i.val
  · simp [h]
  · simp [h, Ne.symm h]

def rowFunctional (n : ℕ) (r : V n) : V n →ₗ[F₂] F₂ where
  toFun := fun x => r ⬝ᵥ x
  map_add' := fun x y => dotProduct_add r x y
  map_smul' := fun a x => dotProduct_smul a r x

def basisBit (n j : ℕ) : V n :=
  fun i => if j = i.val then 1 else 0

theorem basisBit_eq {n j : ℕ} (hj : j < n) :
    basisBit n j = Pi.single (⟨j,hj⟩ : Fin n) 1 := by
  funext i
  simp only [basisBit, Pi.single_apply, Fin.ext_iff, eq_comm]

def solvePivotLin (n : ℕ) (p : Pivot) : V n →ₗ[F₂] V n :=
  LinearMap.id + (rowFunctional n (rowVec n p.2)).smulRight (basisBit n p.1)

theorem solvePivotLin_apply {n : ℕ} (p : Pivot) (hj : p.1 < n) (x : V n) :
    solvePivotLin n p x = x + (rowVec n p.2 ⬝ᵥ x) • Pi.single (⟨p.1,hj⟩ : Fin n) 1 := by
  rw [solvePivotLin, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, basisBit_eq hj]
  rfl

theorem solvePivot_vec {n : ℕ} (p : Pivot) (hj : p.1 < n)
    (hp : p.2.length = n) (r : Row) (hr : r.length = n) :
    rowVec n (solvePivot r p) = solvePivotLin n p (rowVec n r) := by
  rw [solvePivotLin_apply p hj, ← rowDot hp hr]
  unfold solvePivot
  cases h : listDot p.2 r with
  | false => simp
  | true =>
    simp only [ite_true, bitValue_true, one_smul]
    rw [rowVec_xor hr (by simp [listSingle, hr]), hr, rowSingle hj]

def solveLin (n : ℕ) : Pivots → V n →ₗ[F₂] V n
  | [] => LinearMap.id
  | p :: ps => (solvePivotLin n p).comp (solveLin n ps)

private theorem tail_valid {n : ℕ} {p : Pivot} {ps : Pivots}
    (h : PivotValid n (p :: ps)) : PivotValid n ps :=
  ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp h.2).2⟩

theorem solve_vec {n : ℕ} {ps : Pivots} (h : PivotValid n ps) (r : Row) (hr : r.length = n) :
    rowVec n (solve ps r) = solveLin n ps (rowVec n r) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hj,hp,_⟩ := h.1 p (List.mem_cons_self ..)
    rw [solve_cons, solvePivot_vec p hj hp _ ((solve_length ps r).trans hr), ih (tail_valid h)]
    rfl

def equations (n : ℕ) (rs : List Row) : Submodule F₂ (V n) :=
  ⨅ r : {r // r ∈ rs}, (rowFunctional n (rowVec n r.val)).ker

theorem mem_equations (n : ℕ) (rs : List Row) (x : V n) :
    x ∈ equations n rs ↔ ∀ r ∈ rs, rowVec n r ⬝ᵥ x = 0 := by
  unfold equations
  rw [Submodule.mem_iInf]
  constructor
  · intro h r hr
    exact LinearMap.mem_ker.mp (h ⟨r,hr⟩)
  · intro h r
    exact LinearMap.mem_ker.mpr (h r.val r.property)

theorem solveLin_annihilates (n : ℕ) (ps : Pivots) (h : PivotValid n ps) (x : V n) :
    ∀ p ∈ ps, rowVec n p.2 ⬝ᵥ solveLin n ps x = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    obtain ⟨hj,hp,hbit⟩ := h.1 p (List.mem_cons_self ..)
    change rowVec n q.2 ⬝ᵥ solvePivotLin n p (solveLin n ps x) = 0
    rw [solvePivotLin_apply p hj, dotProduct_add, dotProduct_smul, dotProduct_single,
      mul_one, rowVec]
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [hbit, bitValue_true, smul_eq_mul, mul_one]
      exact CharTwo.add_self_eq_zero _
    · have hz := (List.pairwise_cons.mp h.2).1 q hq
      rw [hz, bitValue_false, smul_zero, add_zero]
      exact ih (tail_valid h) q hq

theorem solveLin_fixed (n : ℕ) (ps : Pivots) (h : PivotValid n ps) (x : V n)
    (hx : ∀ p ∈ ps, rowVec n p.2 ⬝ᵥ x = 0) : solveLin n ps x = x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hj := (h.1 p (List.mem_cons_self ..)).1
    change solvePivotLin n p (solveLin n ps x) = x
    rw [ih (tail_valid h) (fun q hq => hx q (List.mem_cons_of_mem _ hq)),
      solvePivotLin_apply p hj, hx p (List.mem_cons_self ..), zero_smul, add_zero]

theorem solveLin_range (n : ℕ) (ps : Pivots) (h : PivotValid n ps) :
    (solveLin n ps).range = equations n (ps.map Prod.snd) := by
  ext x
  rw [LinearMap.mem_range, mem_equations]
  constructor
  · rintro ⟨y,rfl⟩ r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact solveLin_annihilates n ps h y p hp
  · intro hx
    exact ⟨x, solveLin_fixed n ps h x (fun p hp => hx p.2 (List.mem_map_of_mem hp))⟩

end HaltingLCS.NativeBinaryNullspace
