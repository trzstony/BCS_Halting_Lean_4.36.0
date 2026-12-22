import NativeActualNestedLaw
import NativeActualNestedShape

/-! Exactly the same emitted nested table, indexed in the dense cone's
native width-list order. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeActualNestedEnumeration

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeActualNestedShape
open HaltingLCS.NativeKernelNestedViews (shortTable flattenView renumber globalCount denseNameCount)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeOrderedViewFidelity (Witness)
open scoped BigOperators

noncomputable section

attribute [local irreducible] nth NativeKernelViews.table ws outerAt innerAt
  NativeKernelNestedViews.widths denseNameCount globalCount

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)

local notation "W" => ws S mat budget μs
local notation "o" => outerAt S mat budget μs
local notation "I" => Fin (ws S mat budget μs).length
local notation "T" => innerIndex S mat budget μs
local notation "E" => (finCongr (ws_length S mat budget μs))
local notation "table" => NativeKernelViews.table ((budget,n,mat),List.ofFn μs)

private theorem ofFn_through_cast {A : Type} {a b : ℕ} (h : a = b) (f : Fin b → A) :
    List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by
  subst b
  rfl

theorem outerList : List.ofFn o = table := by
  unfold outerAt outerIndex
  exact (ofFn_through_cast (ws_length S mat budget μs) (nth S mat budget μs)).trans
    (exactTable S mat budget μs).symm

theorem widths_outerList :
    NativeKernelNestedViews.widths (List.ofFn o) = W := by
  have H := (outerList S mat budget μs).trans (exactTable S mat budget μs)
  have H' := congrArg (NativeKernelNestedViews.widths : List CoefficientView → List ℕ) H
  exact H'.trans (show NativeKernelNestedViews.widths (List.ofFn (nth S mat budget μs)) = W from by
    unfold ws
    rfl)

theorem output_width : denseNameCount (n,table) = globalCount n + (W).sum := by
  unfold denseNameCount ws
  rw [exactTable]

variable (S' : ∀ i : Fin (ws S mat budget μs).length, Selected (outerArity S mat budget μs i))
local notation "v" => innerAt S mat budget μs S'

theorem localTable (i : I) :
    NativeKernelViews.table (NativeKernelNestedViews.inputFor (o i)) = List.ofFn (v i) := by
  unfold innerAt
  exact NativeActualNestedLaw.inner_table (o i) (S' i)

abbrev lengthAt (i : I) : ℕ := layerCount (outerArity S mat budget μs i)
local notation "L" => lengthAt S mat budget μs

def ordinalKey (s : Σ i, T i) : ℕ :=
  (finSigmaFinEquiv (n := L) s).val

def flatAt (s : Σ i, T i) : CoefficientView :=
  renumber (flattenView (((W,globalCount n),(s.1.val,0)),(o s.1,v s.1 s.2)),
    ordinalKey S mat budget μs s)

def viewKey : (Σ i, T i) ↪ ℕ :=
  ⟨ordinalKey S mat budget μs, Fin.val_injective.comp (finSigmaFinEquiv (n := L)).injective⟩

private theorem key_unwrap {A : Type} (f : A → ℕ) (hf : Function.Injective f)
    (a : A) (z : CoefficientView) :
    (Function.Embedding.mk f hf) a = (renumber (z,f a)).2.1 := rfl

theorem key_at (s : Σ i, T i) :
    viewKey S mat budget μs s = (flatAt S mat budget μs S' s).2.1 := by
  unfold viewKey flatAt
  apply key_unwrap

theorem flat_witness (s : Σ i, T i) :
    Witness (dense S mat budget μs S') s (flatAt S mat budget μs S' s) := by
  unfold flatAt
  exact dense_witness S mat budget μs S' s.1 s.2 (ordinalKey S mat budget μs s)

theorem flat_width (s : Σ i, T i) :
    let e := flatAt S mat budget μs S' s
    e.2.2.2.1.2.2.length = e.2.2.1.length := by
  rcases s with ⟨i,t⟩
  let u := v i t
  have h : u.2.2.2.1.2.2.length = u.2.2.1.length := by
    unfold u innerAt
    exact nth_readoutWidth (S' i) (NativeNestedKernelInput.innerData (o i)).2.2.1 (o i).1
      (fun _ => (1,outerArity S mat budget μs i)) t
  unfold flatAt
  simpa only [renumber,flattenView,List.length_map] using h

theorem short_change_widths {r n : ℕ} {l : Fin r → ℕ}
    (out : Fin r → CoefficientView) (inn : ∀ i, Fin (l i) → CoefficientView)
    (s : Σ i, Fin (l i)) (ww : List ℕ)
    (hW : NativeKernelNestedViews.widths (List.ofFn out) = ww) :
    NativeKernelShortOrdinals.shortAt (n := n) out inn s =
      renumber (flattenView (((ww,globalCount n),(s.1.val,0)),(out s.1,inn s.1 s.2)),
        (finSigmaFinEquiv (n := l) s).val) := by
  unfold NativeKernelShortOrdinals.shortAt
  rw [hW]

theorem shortTable_exact :
    shortTable (n,table) =
      List.ofFn (flatAt S mat budget μs S' ∘ (finSigmaFinEquiv (n := L)).symm) := by
  rw [← outerList S mat budget μs, NativeKernelShortOrdinals.short_exact o v
    (localTable S mat budget μs S')]
  apply congrArg List.ofFn
  funext j
  change NativeKernelShortOrdinals.shortAt (n := n) o v ((finSigmaFinEquiv (n := L)).symm j) = _
  exact short_change_widths o v ((finSigmaFinEquiv (n := L)).symm j) W (widths_outerList S mat budget μs)

end
end HaltingLCS.NativeActualNestedEnumeration

#print axioms HaltingLCS.NativeActualNestedEnumeration.key_at
#print axioms HaltingLCS.NativeActualNestedEnumeration.flat_witness
#print axioms HaltingLCS.NativeActualNestedEnumeration.flat_width
#print axioms HaltingLCS.NativeActualNestedEnumeration.shortTable_exact
