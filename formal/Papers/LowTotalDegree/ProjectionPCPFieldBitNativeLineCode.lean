module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAffine
public import Papers.LowTotalDegree.ProjectionPCPNativeFirstTwo
import Mathlib.Tactic

/-! The canonical two-label line packet is obtained by evaluating the
actual affine parameter points in coefficient order, then selecting the
first two distinct packed point labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCode

open Turing.MultiTapeTM BCSHalting LocalVerifierSampler CanonicalVerifierLines
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeAffine
open ProjectionPCPNativeFirstTwo

abbrev Input := LineData × List (List Bool)

def inputEncoding : Input ↪ List Bool :=
  encPair lineDataEncoding (encList encBits)

def labels (p : Input) : List ℕ :=
  (affineParameters p).map nativePointCode

theorem labels_polytime : ComputableInPolyTime labels inputEncoding listNatEncoding :=
  (ComputableInPolyTime.map nativePointCode_polytime).comp affineParameters_polytime

def nativeLineCode (p : Input) : Option (ℕ × ℕ) :=
  nativeFirstTwo (labels p)

theorem nativeLineCode_polytime :
    ComputableInPolyTime nativeLineCode inputEncoding (encOption (encPair encNat encNat)) :=
  nativeFirstTwo_polytime.comp labels_polytime

private theorem min_val_eq_of_image {a : ℕ} (xs : Finset ℕ) (s : Finset (Fin a))
    (hx : xs.Nonempty) (hs : s.Nonempty) (he : xs = s.image Fin.val) :
    xs.min' hx = (s.min' hs).val := by
  subst xs
  exact Finset.min'_image (f := fun i : Fin a => i.val) (fun _ _ h => h) s hx

theorem nativeLineCode_exact_of_labels {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {q n : ℕ} (e : F ≃ Fin q) (l : Line F n) (p : Input)
    (hl : (labels p).toFinset = (labeledLine e l).image Fin.val) :
    nativeLineCode p = some ((first e l).val, (second e l).val) := by
  let xs := (labels p).toFinset
  have h : xs.Nonempty := by
    change (labels p).toFinset.Nonempty
    rw [hl]
    exact (labeledLine_nonempty e l).image _
  have h₁ : xs.min' h = (first e l).val :=
    min_val_eq_of_image _ _ h (labeledLine_nonempty e l) hl
  have hr : xs.erase (xs.min' h) = ((labeledLine e l).erase (first e l)).image Fin.val := by
    rw [h₁, show xs = _ from hl, Finset.image_erase Fin.val_injective]
  have h' : (xs.erase (xs.min' h)).Nonempty := hr.symm ▸ (rest_nonempty e l).image _
  have h₂ : (xs.erase (xs.min' h)).min' h' = (second e l).val :=
    min_val_eq_of_image _ _ h' (rest_nonempty e l) hr
  exact (nativeFirstTwo_exact (labels p) h h').trans
    (congrArg some (congrArg₂ Prod.mk h₁ h₂))

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCode
