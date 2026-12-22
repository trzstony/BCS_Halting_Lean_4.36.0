import NativeNestedDenseModel
import NativeKernelNestedViews
import NativeOrderedViewFidelity

/-! The exact numeric flattenView transports the ordered legal-view
certificate, preserving repeated input slots. The dense table glue
also retains linearity of all honest answer coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeActualDenseViewJoin

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeLegalViewPackets HaltingLCS.NativeOrderedViewFidelity
open HaltingLCS.NativeKernelNestedViews (flattenView renumber)
open HaltingLCS.NativeNestedDenseNames (wired)
open HaltingLCS.NativeNestedDenseModel

noncomputable section

variable {N : ℕ} {widths : List ℕ} {T : Fin widths.length → Type} [∀ r, Fintype (T r)]
variable (outer : Fin widths.length → CoefficientView)
variable (hin : ∀ r i, i ∈ (outer r).2.2.1 → i < N)

abbrev slotsOf (r : Fin widths.length) : List ℕ := (outer r).2.2.1

variable (W : (r : Fin widths.length) → Views (LocalSize (slotsOf outer) r) (T r))

abbrev dense : Views (N+widths.sum) (Σ r, T r) :=
  flatViews W (innerName (slotsOf outer) hin)

private theorem resize_range {K a b : ℕ} {R : Type} (V : Views K R) (r : R)
    (rs : List NativeCoefficientRows.Row) (e : a = b) (h : b = V.width r)
    (H : NativeBinarySelection.rowSpace b rs =
      (V.legal r).comap (LinearMap.pi fun i : Fin (V.width r) =>
        LinearMap.proj (Fin.cast h.symm i))) :
    NativeBinarySelection.rowSpace a rs =
      (V.legal r).comap (LinearMap.pi fun i : Fin (V.width r) =>
        LinearMap.proj (Fin.cast (e.trans h).symm i)) := by
  subst a
  exact H

theorem flattenWitness (r : Fin widths.length) (t : T r)
    (v : CoefficientView) (h : Witness (W r) t v) (key : ℕ) :
    Witness (dense outer hin W) ⟨r,t⟩
      (flattenView (((widths,N),(r.val,key)),(outer r,v))) := by
  let f := fun j => wired (((widths,N),(r.val,(slotsOf outer) r)),j)
  have hw : (v.2.2.1.map f).length = (W r).width t := (List.length_map f).trans h.size_eq
  refine ⟨hw, ?_, ?_⟩
  · intro j
    have hjlt : j.val < (v.2.2.1.map f).length := j.isLt
    let i : Fin v.2.2.1.length := ⟨j.val, by simpa only [List.length_map] using hjlt⟩
    have hcast : Fin.cast h.size_eq i = Fin.cast hw j := rfl
    change (v.2.2.1.map f).get j =
      (innerName (slotsOf outer) hin r ((W r).index t (Fin.cast hw j))).val
    have hj : (v.2.2.1.map f).get j = f (v.2.2.1.get i) := by
      change (v.2.2.1.map f)[j.val]'hjlt = f (v.2.2.1[i.val]'i.isLt)
      rw [List.getElem_map]
    rw [hj, h.exactIndex i, hcast]
    exact (HaltingLCS.NativeNestedDenseEquiv.liftName_numeric N widths ((slotsOf outer) r) r
      (hin r) ((W r).index t (Fin.cast hw j))).symm
  · exact resize_range (W r) t (computeView v).2.2.2.1 (List.length_map f) h.size_eq h.exactRange

theorem flatten_readout_width (r : Fin widths.length) (v : CoefficientView) (key : ℕ)
    (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    let y := flattenView (((widths,N),(r.val,key)),(outer r,v))
    y.2.2.2.1.2.2.length = y.2.2.1.length := by
  simpa only [flattenView, List.length_map] using h

theorem renumber_readout_width (v : CoefficientView) (key : ℕ)
    (h : v.2.2.2.1.2.2.length = v.2.2.1.length) :
    (renumber (v,key)).2.2.2.1.2.2.length = (renumber (v,key)).2.2.1.length :=
  h

/-- The key renumbering changes no geometry, legal coefficient matrix or slots. -/
theorem renumberWitness {A : ℕ} {S : Type} [Fintype S] {V : Views A S} {r : S}
    {v : CoefficientView} (h : Witness V r v) (key : ℕ) :
    Witness V r (renumber (v,key)) :=
  ⟨h.size_eq, h.exactIndex, h.exactRange⟩

variable {n : ℕ} (g : Word n →ₗ[Bit] Word N)
variable (gInner : (r : Fin widths.length) → Word n →ₗ[Bit] Word (LocalSize (slotsOf outer) r))

/-- Linear gluing of the already checked honest outer and all inner proof
extensions in the exact dense numerical namespace. -/
def glueLinear : Word n →ₗ[Bit] Word (N + widths.sum) where
  toFun x := glue (slotsOf outer) (g x) (fun r => gInner r x)
  map_add' x y := by
    funext i
    obtain ⟨j,rfl⟩ := (HaltingLCS.NativeNestedDenseEquiv.equiv N widths).surjective i
    cases j <;> simp [glue, map_add, Pi.add_apply]
  map_smul' a x := by
    funext i
    obtain ⟨j,rfl⟩ := (HaltingLCS.NativeNestedDenseEquiv.equiv N widths).surjective i
    cases j <;> simp [glue, map_smul, Pi.smul_apply]

@[simp] theorem glueLinear_outer (x : Word n) (j : Fin N) :
    glueLinear outer g gInner x (outerName (widths := widths) j) = g x j :=
  glue_outer (slotsOf outer) (g x) (fun r => gInner r x) j

variable (V : Views N (Fin widths.length))
variable (hindex : ∀ r, (outer r).2.2.1.length = V.width r)
variable (hslot : ∀ r (j : Fin (outer r).2.2.1.length),
  (outer r).2.2.1.get j = (V.index r (Fin.cast (hindex r) j)).val)

include hslot

/-- Exact robustness under the same numeric wire used by flattenView. This
also fixes the designated-name injection used by the final CVY locations. -/
theorem denseRobust
    (p : PMF (Fin widths.length)) (q : (r : Fin widths.length) → PMF (T r))
    (C : Submodule Bit (Word n)) (μ : PMF (Fin n)) (input : Fin n → Fin N)
    {K J : ℝ} (hK : 0 ≤ K) (hOuter : Robust V p C μ input K)
    (hInner : ∀ r, Robust (W r) (q r) (V.legal r) (viewUniform V r)
      (inputName V (slotsOf outer) hindex r) J) :
    Robust (dense outer hin W) (flatLaw p q) C μ (outerName (widths := widths) ∘ input) (K*J) :=
  robust V (slotsOf outer) hindex hslot hin W p q C μ input hK hOuter hInner

theorem glueLinear_legal
    (he : ∀ x r j, gInner r x (inputName V (slotsOf outer) hindex r j) = g x (V.index r j))
    (hlegal : ∀ x r t, restrict (W r) t (gInner r x) ∈ (W r).legal t)
    (x : Word n) (t : Σ r, T r) :
    restrict (dense outer hin W) t (glueLinear outer g gInner x) ∈
      (dense outer hin W).legal t :=
  glue_legal V (slotsOf outer) hindex hslot hin W (g x) (fun r => gInner r x) (he x) (hlegal x) t

end
end HaltingLCS.NativeActualDenseViewJoin

#print axioms HaltingLCS.NativeActualDenseViewJoin.flattenWitness
#print axioms HaltingLCS.NativeActualDenseViewJoin.renumberWitness
#print axioms HaltingLCS.NativeActualDenseViewJoin.glueLinear_legal
#print axioms HaltingLCS.NativeActualDenseViewJoin.denseRobust
