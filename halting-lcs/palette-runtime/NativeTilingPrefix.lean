import NativeAlphabet
import RelatorFidelity
import NormalizeCorrect
import MarkedWindowCompiler
import NormalizedMachineBridge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-! Polynomial-time fixed-source prefix to literal tiling-relator syntax.
Integer colors and generator labels use the explicit native enumeration,
with a checked interpretation in the underlying marked Wang compiler. -/

namespace HaltingLCS.NativeTilingPrefix

open Turing Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeAlphabet HaltingLCS.NativeLocalRuleFidelity
open HaltingLCS.NativeRelatorSyntax HaltingLCS.RelatorFidelity
open HaltingLCS.MarkedReturn HaltingLCS.HardwiredInput HaltingLCS.NormalizeCorrect
open HaltingLCS.DesignatedCorner HaltingLCS.MarkedWindowCompiler
open HaltingLCS.SeparatorTableau HaltingLCS.NormalizedMachineBridge

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {nq ns : ℕ}
variable (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns)

def run (xs : List ℕ) : Output := emit (NativePalette.palette (fixedInput M eq es xs))

theorem run_polytime : ComputableInPolyTime (run M eq es) (encList encNat) encOutput :=
  emit_polytime.comp (fixedSourcePalette_polytime M eq es)

section Fidelity

variable [DecidableEq Γ] [DecidableEq Λ]
variable (xs : List Γ)

abbrev namedSites := (sites eq es xs.length).map (siteCode eq es)
abbrev labelCount := (namedSites eq es xs).length

def siteAt (i : Fin (labelCount eq es xs)) : Site (Symbol Γ) (Control xs.length Λ) :=
  (sites eq es xs.length).get (Fin.cast (by simp [namedSites]) i)

theorem namedSites_get (i : Fin (labelCount eq es xs)) :
    (namedSites eq es xs).get i = siteCode eq es (siteAt eq es xs i) := by
  simp [namedSites, siteAt, List.get_eq_getElem]

theorem siteAt_surjective : Function.Surjective (siteAt eq es xs) := by
  intro s
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_sites eq es xs.length s)
  exact ⟨i.cast (by simp [namedSites]), hi⟩

def valid (p : WangPatchCompiler.Patch (labelCount eq es xs)) : Bool :=
  decide (Local (normalize M xs) leftMark (siteAt eq es xs p.1.1)
    (siteAt eq es xs p.1.2.1) (siteAt eq es xs p.1.2.2) (siteAt eq es xs p.2.2.1))

def marked (i : Fin (labelCount eq es xs)) : Bool := (siteAt eq es xs i).marked
def tiles : Wang.TileSet := WangPatchCompiler.compile (valid M eq es xs)
def marks : Finset (Fin (tiles M eq es xs).length) := designated (valid M eq es xs) (marked eq es xs)

private theorem pack_compile {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool)
    (mk : Fin k → Bool) :
    pack (WangPatchCompiler.compile ok) (designated ok mk) =
      (WangPatchCompiler.allowed ok).map (fun p => ((WangPatchCompiler.tile p).toTuple, mk (center p))) := by
  apply List.ext_getElem
  · simp only [pack, List.length_map, List.length_finRange, WangPatchCompiler.compile]
  · intro i hi hi'
    have hj : i < (WangPatchCompiler.compile ok).length := by
      simpa only [pack, List.length_map, List.length_finRange] using hi
    let j : Fin (WangPatchCompiler.compile ok).length := ⟨i, hj⟩
    have hd : decide (j ∈ designated ok mk) = mk (center (compiledPatch ok j)) :=
      (Bool.decide_congr (mem_designated ok mk j)).trans Bool.decide_eq_true
    simp only [pack, List.getElem_map, List.getElem_finRange, atTile]
    change (((WangPatchCompiler.compile ok).get j).toTuple, decide (j ∈ designated ok mk)) =
      ((WangPatchCompiler.tile (compiledPatch ok j)).toTuple, mk (center (compiledPatch ok j)))
    rw [compiled_get, hd]

theorem palette_eq_pack :
    NativePalette.palette (fixedInput M eq es (xs.map fun s => (es s).val)) =
      pack (tiles M eq es xs) (marks M eq es xs) := by
  rw [fixedInput_eq]
  rw [NativePalette.palette_agree (codedEnv M xs eq es) (namedSites eq es xs) (valid M eq es xs)]
  · change _ = pack (WangPatchCompiler.compile (valid M eq es xs))
      (designated (valid M eq es xs) (marked eq es xs))
    rw [pack_compile]
    apply List.map_congr_left
    intro p _
    have hm (i : Fin (labelCount eq es xs)) :
        (((namedSites eq es xs).get i).1 && ((namedSites eq es xs).get i).2.1) =
          marked eq es xs i := by
      rw [namedSites_get]
      rfl
    exact congrArg (fun b => ((WangPatchCompiler.tile p).toTuple, b)) (hm p.1.2.1)
  · intro p
    simp only [namedSites_get, verify_exact, valid]

theorem run_eq_tiling_relators :
    run M eq es (xs.map fun a => (es a).val) =
      ((tilingRelators (tiles M eq es xs)).map expr, expr (markExpression (marks M eq es xs))) := by
  rw [run, palette_eq_pack, emit_agree]

theorem valid_at (s : ℤ → ℤ → Fin (labelCount eq es xs)) (x y : ℤ) :
    valid M eq es xs (windowAt s x y) = true ↔
      At (normalize M xs) leftMark (fun z w => siteAt eq es xs (s z w)) x y := by
  simp only [valid, windowAt, WangPatchCompiler.patchAt, At, decide_eq_true_eq,
    sub_add_cancel, show x - 1 + 2 = x + 1 by omega]

theorem marked_tiling_iff_plane :
    HasDesignatedPeriodicTiling (tiles M eq es xs) (marks M eq es xs) ↔
      MarkedPlane (normalize M xs) leftMark := by
  change HasDesignatedPeriodicTiling (WangPatchCompiler.compile (valid M eq es xs))
    (designated (valid M eq es xs) (marked eq es xs)) ↔ _
  rw [compile_marked_correct]
  constructor
  · rintro ⟨f, m, n, hm, hn, hx, hy, hf, hmark⟩
    exact ⟨fun x y => siteAt eq es xs (f x y), m, n, hm, hn,
      fun x y => congrArg (siteAt eq es xs) (hx x y),
      fun x y => congrArg (siteAt eq es xs) (hy x y),
      fun x y => (valid_at M eq es xs f x y).mp (hf x y), hmark⟩
  · rintro ⟨s, m, n, hm, hn, hx, hy, hs, hmark⟩
    classical
    let g (a : Site (Symbol Γ) (Control xs.length Λ)) : Fin (labelCount eq es xs) :=
      Classical.choose (siteAt_surjective eq es xs a)
    have hg (a : Site (Symbol Γ) (Control xs.length Λ)) :
        siteAt eq es xs (g a) = a := Classical.choose_spec (siteAt_surjective eq es xs a)
    let f (x y : ℤ) := g (s x y)
    refine ⟨f, m, n, hm, hn, fun x y => congrArg g (hx x y),
      fun x y => congrArg g (hy x y), ?_, ?_⟩
    · intro x y
      apply (valid_at M eq es xs f x y).mpr
      simpa only [At, f, hg] using hs x y
    · simpa only [marked, f, hg] using hmark

theorem halts_iff_marked_tiling :
    (TM0.eval M xs).Dom ↔ HasDesignatedPeriodicTiling (tiles M eq es xs) (marks M eq es xs) :=
  (halts_iff_normalized_accepts_at_left M xs).trans
    ((marked_tiling_iff_plane M eq es xs).trans
      (marked_plane_iff_left_returning (normalize M xs) leftMark)).symm

theorem halts_iff_finite_model :
    (TM0.eval M xs).Dom ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) (TilingGenerator (tiles M eq es xs).length) →ₐ[ZMod 2] R),
        φ (markExpression (marks M eq es xs)).polynomial ≠ 0 ∧
        ∀ p ∈ tilingRelators (tiles M eq es xs), φ p.polynomial = 0 :=
  (halts_iff_marked_tiling M eq es xs).trans
    (designated_periodic_iff_finite_relator_model (tiles M eq es xs) (marks M eq es xs))

end Fidelity
end HaltingLCS.NativeTilingPrefix

#print axioms HaltingLCS.NativeTilingPrefix.run_polytime
#print axioms HaltingLCS.NativeTilingPrefix.run_eq_tiling_relators
#print axioms HaltingLCS.NativeTilingPrefix.marked_tiling_iff_plane
#print axioms HaltingLCS.NativeTilingPrefix.halts_iff_finite_model
