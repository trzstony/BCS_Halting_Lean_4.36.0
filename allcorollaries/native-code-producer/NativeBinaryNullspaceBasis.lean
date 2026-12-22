import NativeBinaryNullspaceCorrect
import Mathlib.LinearAlgebra.Pi

/-! The executable nullspace program returns an independent spanning list
for exactly the equations of the given binary matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace HaltingLCS.NativeBinaryNullspace

open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open Cslib.BitString (listSingle listSingles)
open Submodule

theorem mem_equations_span (n : ℕ) (rs : List Row) (x : V n) :
    x ∈ equations n rs ↔ ∀ y ∈ rowSpace n rs, y ⬝ᵥ x = 0 := by
  rw [mem_equations]
  constructor
  · intro h
    have ht : rowSpace n rs ≤ (rowFunctional n x).ker := by
      apply span_le.mpr
      rintro y ⟨r,hr,rfl⟩
      apply LinearMap.mem_ker.mpr
      change x ⬝ᵥ rowVec n r = 0
      rw [dotProduct_comm]
      exact h r hr
    intro y hy
    have hk := LinearMap.mem_ker.mp (ht hy)
    change x ⬝ᵥ y = 0 at hk
    rwa [dotProduct_comm] at hk
  · intro h r hr
    exact h (rowVec n r) (subset_span ⟨r,hr,rfl⟩)

theorem equations_eq_of_span_eq {n : ℕ} {r s : List Row}
    (h : rowSpace n r = rowSpace n s) : equations n r = equations n s := by
  ext x
  rw [mem_equations_span, mem_equations_span, h]

theorem scanned_equations {n : ℕ} (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    equations n ((scan n rs).1.map Prod.snd) = equations n rs :=
  equations_eq_of_span_eq ((scan_correct rs hw).pivot_span.trans (scan_correct rs hw).retained_span)

theorem projectedRows_width (n : ℕ) (rs : List Row) (r : Row)
    (hr : r ∈ projectedRows (n,rs)) : r.length = n := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  rw [solve_length]
  simp [listSingle]

theorem projectedRows_span (n : ℕ) (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    rowSpace n (projectedRows (n,rs)) = equations n rs := by
  let ps := (scan n rs).1
  let L := solveLin n ps
  let B := Pi.basisFun F₂ (Fin n)
  have hvalid := (scan_correct rs hw).pivots_valid
  have hset : rowSet n (projectedRows (n,rs)) = Set.range (L ∘ B) := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      let i : Fin n := ⟨j,List.mem_range.mp hj⟩
      refine ⟨i, ?_⟩
      have hwj : (listSingle n j).length = n := by simp [listSingle]
      rw [solve_vec hvalid _ hwj, rowSingle i.isLt]
      simp [L, B, ps, Pi.basisFun_apply]
    · rintro ⟨i,rfl⟩
      refine ⟨solve ps (listSingle n i), List.mem_map.mpr
        ⟨listSingle n i,List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,rfl⟩,rfl⟩, ?_⟩
      rw [solve_vec hvalid _ (by simp [listSingle]), rowSingle i.isLt]
      simp [L, B, ps, Pi.basisFun_apply]
  have hImage : Set.range (L ∘ B) = L '' Set.range B := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨B i, ⟨i,rfl⟩, rfl⟩
    · rintro ⟨b,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [rowSpace, hset, hImage, ← Submodule.map_span, B.span_eq, ← LinearMap.range_eq_map]
  exact (solveLin_range n ps hvalid).trans (scanned_equations rs hw)

theorem basisProgram_span (n : ℕ) (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    rowSpace n (basisProgram (n,rs)) = equations n rs := by
  exact ((scan_correct (projectedRows (n,rs)) (projectedRows_width n rs)).retained_span).trans
    (projectedRows_span n rs hw)

theorem basisProgram_independent (n : ℕ) (rs : List Row) :
    LinearIndependent F₂ (rowFamily n (basisProgram (n,rs))) :=
  (scan_correct (projectedRows (n,rs)) (projectedRows_width n rs)).independent

end HaltingLCS.NativeBinaryNullspace

#print axioms HaltingLCS.NativeBinaryNullspace.basisProgram_polytime
#print axioms HaltingLCS.NativeBinaryNullspace.basisProgram_span
#print axioms HaltingLCS.NativeBinaryNullspace.basisProgram_independent
