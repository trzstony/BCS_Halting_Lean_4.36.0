import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelNearest

/-! Exact transport from the mathematical view coordinates to explicit
finite code/name tables. Reindexing the ordered slots preserves their
multiplicities, exact branch means and the checked robustness constant. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeCanonicalViewTransport

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSCodeView HaltingLCSKernelSampler CVY
open scoped BigOperators

noncomputable section

variable {k n : ℕ} {R : Type}

private def pull {b d : ℕ} (e : Fin d → Fin b) : Word b →ₗ[Bit] Word d :=
  LinearMap.pi (fun i => LinearMap.proj (e i))

abbrev relabel (V : Views k R) (name : Fin k ≃ Fin k)
    (slot : ∀ r, Fin (V.width r) ≃ Fin (V.width r)) : Views k R where
  width := V.width
  positive := V.positive
  index := fun r s => name (V.index r (slot r s))
  legal := fun r => (V.legal r).comap (pull (slot r).symm)

variable (V : Views k R) (name : Fin k ≃ Fin k)
  (slot : ∀ r, Fin (V.width r) ≃ Fin (V.width r))

theorem mem_legal_relabel (r : R) (w : Word (V.width r)) :
    w ∈ (relabel V name slot).legal r ↔ (w ∘ (slot r).symm) ∈ V.legal r := Iff.rfl

theorem mem_legal_relabel_comp (r : R) (w : Word (V.width r)) :
    (w ∘ slot r) ∈ (relabel V name slot).legal r ↔ w ∈ V.legal r := by
  rw [mem_legal_relabel]
  have he : w ∘ slot r ∘ (slot r).symm = w := by
    funext i
    simp [Function.comp_def]
  rw [Function.comp_assoc, he]

theorem restrict_relabel (r : R) (w : Word k) :
    restrict (relabel V name slot) r w = restrict V r (w ∘ name) ∘ slot r := rfl

theorem relabel_honest (r : R) (w : Word k) :
    restrict (relabel V name slot) r (w ∘ name.symm) ∈ (relabel V name slot).legal r ↔
      restrict V r w ∈ V.legal r := by
  rw [restrict_relabel, mem_legal_relabel_comp]
  have he : w ∘ name.symm ∘ name = w := by
    funext i
    simp [Function.comp_def]
  rw [Function.comp_assoc, he]

theorem distView_relabel (r : R) (u w : Word (V.width r)) :
    distView (relabel V name slot) r (u ∘ slot r) (w ∘ slot r) = distView V r u w := by
  exact Fintype.expect_equiv (slot r) _ _ (fun _ => rfl)

theorem viewDistance_relabel (r : R) (u : Word (V.width r)) :
    viewDistance (relabel V name slot) r (u ∘ slot r) = viewDistance V r u := by
  let W := relabel V name slot
  apply le_antisymm
  · let w := nearestView V r u
    let z : W.legal r := ⟨w.val ∘ slot r, (mem_legal_relabel_comp V name slot r w.val).mpr w.property⟩
    calc
      viewDistance W r (u ∘ slot r) ≤ distView W r (u ∘ slot r) z.val :=
        viewDistance_le W r (u ∘ slot r) z
      _ = viewDistance V r u := distView_relabel V name slot r u w.val
  · let z := nearestView W r (u ∘ slot r)
    let w : V.legal r := ⟨z.val ∘ (slot r).symm, (mem_legal_relabel V name slot r z.val).mp z.property⟩
    have he : w.val ∘ slot r = z.val := by
      funext i
      change z.val ((slot r).symm ((slot r) i)) = z.val i
      exact congrArg z.val ((slot r).symm_apply_apply i)
    calc
      viewDistance V r u ≤ distView V r u w.val := viewDistance_le V r u w
      _ = distView W r (u ∘ slot r) (w.val ∘ slot r) := (distView_relabel V name slot r u w.val).symm
      _ = viewDistance W r (u ∘ slot r) := congrArg (distView W r (u ∘ slot r)) he

variable [Fintype R]

theorem robust_relabel (p : PMF R) (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (input : Fin n → Fin k) (K : ℝ)
    (h : Robust V p C μ input K) :
    Robust (relabel V name slot) p C μ (name ∘ input) K := by
  intro w
  have he : (fun r => viewDistance (relabel V name slot) r
      (restrict (relabel V name slot) r w)) =
      (fun r => viewDistance V r (restrict V r (w ∘ name))) := by
    funext r
    rw [restrict_relabel]
    exact viewDistance_relabel V name slot r (restrict V r (w ∘ name))
  rw [he]
  exact h (w ∘ name)

theorem slotMean_relabel (p : PMF R) (f : Fin k → ℝ) :
    bitRealExpect (slotLaw (relabel V name slot) p) f =
      bitRealExpect (slotLaw V p) (f ∘ name) := by
  rw [expect_slotLaw, expect_slotLaw]
  apply congrArg (bitRealExpect p)
  funext r
  exact Fintype.expect_equiv (slot r) _ _ (fun _ => rfl)

theorem mixedMean_relabel (p : PMF R) (input : Fin n → Fin k) (μ : PMF (Fin n))
    (f : Fin k → ℝ) :
    bitRealExpect (mixedLaw (relabel V name slot) p (name ∘ input) μ) f =
      bitRealExpect (mixedLaw V p input μ) (f ∘ name) := by
  rw [expect_mixedLaw, expect_mixedLaw, slotMean_relabel, Function.comp_assoc]

end

end HaltingLCS.NativeCanonicalViewTransport

#print axioms HaltingLCS.NativeCanonicalViewTransport.viewDistance_relabel
#print axioms HaltingLCS.NativeCanonicalViewTransport.robust_relabel
#print axioms HaltingLCS.NativeCanonicalViewTransport.mixedMean_relabel
