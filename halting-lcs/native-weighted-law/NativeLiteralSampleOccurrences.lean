import NativeLiteralBasisBridge
import NativeCoefficientProductCorrect

set_option maxHeartbeats 450000
set_option maxRecDepth 2200
set_option linter.unusedSimpArgs false

/-! Full occurrence counts for the three native coefficient arrays.
The cartesian product retains duplicates. This bridge covers rank zero. -/

namespace HaltingLCS.NativeLiteralSampleOccurrences

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open HaltingLCS.NativeBasisParametricFive HaltingLCS.NativeLiteralBasisBridge
open HaltingLCS.NativeDetectorFidelity (fieldSeedAt)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeRelationSamples
open HaltingLCS.NativeCoefficientProduct
open Module

noncomputable section
attribute [local irreducible] words rows

def allSeeds (A : Type) [Fintype A] : List A :=
  List.ofFn (Fintype.equivFin A).symm

theorem allSeeds_nodup (A : Type) [Fintype A] : (allSeeds A).Nodup :=
  List.nodup_ofFn_ofInjective (Fintype.equivFin A).symm.injective

theorem mem_allSeeds (A : Type) [Fintype A] (a : A) : a ∈ allSeeds A :=
  List.mem_ofFn.mpr ⟨Fintype.equivFin _ a, Equiv.symm_apply_apply _ _⟩

theorem allSeeds_product (A B : Type) [Fintype A] [Fintype B] :
    (List.product (allSeeds A) (allSeeds B)).Perm (allSeeds (A × B)) := by
  apply (List.perm_ext_iff_of_nodup ((allSeeds_nodup A).product (allSeeds_nodup B))
    (allSeeds_nodup (A × B))).mpr
  rintro ⟨a,b⟩
  change (a,b) ∈ List.product (allSeeds A) (allSeeds B) ↔ (a,b) ∈ allSeeds (A × B)
  exact iff_of_true (List.pair_mem_product.mpr ⟨mem_allSeeds _ _, mem_allSeeds _ _⟩)
    (mem_allSeeds _ _)

def samplerRuns {V : Type} [AddCommGroup V] [Module F₂ V]
    {d : ℕ} (b : Basis (Fin d) F₂ V) : List V :=
  (allSeeds (fromBasis b).Seed).map (fromBasis b).run

theorem samplerRuns_pos {V : Type} [AddCommGroup V] [Module F₂ V]
    {d : ℕ} (b : Basis (Fin d) F₂ V) (hd : 0 < d) :
    samplerRuns b = List.ofFn (fun i => basisSample b (fieldSeedAt d i)) := by
  cases d with
  | zero => omega
  | succ d => simp only [samplerRuns, allSeeds, List.map_ofFn]; rfl

theorem samplerRuns_zero {V : Type} [AddCommGroup V] [Module F₂ V]
    {d : ℕ} (b : Basis (Fin d) F₂ V) (hd : d = 0) :
    samplerRuns b = [0] := by
  subst d
  change (allSeeds Unit).map (fun _ => (0 : V)) = [0]
  simp [allSeeds]

theorem firstWidth_pos (T : Wang.TileSet) : 0 < firstWidth T :=
  List.length_pos_of_mem ((mem_words 8 (count T) []).mpr ⟨by simp, by simp⟩)

variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ r ∈ rs, r.length = firstWidth T) (h : CorrectRows T rs)
local notation "bₙ" => nativeBases T rs hw h
local notation "eₙ" => generatorEquiv T.length

theorem first_runs :
    ((firstRows (count T)).toList.map (interpret eₙ 8)).Perm (samplerRuns (bₙ).first) := by
  have hd : 0 < (bₙ).firstDim := firstWidth_pos T
  rw [samplerRuns_pos (bₙ).first hd]
  exact first_occurrences T rs hw h (firstWidth_pos T)

theorem relation_runs :
    ((samples (firstWidth T,rs)).map (interpret eₙ 8)).Perm
      ((samplerRuns (bₙ).rel).map (fun x : LiteralTests.Rel T => (x : V1 T))) := by
  by_cases hd : 0 < (basisRows (firstWidth T,rs)).length
  · have hd' : 0 < (bₙ).relDim := hd
    rw [samplerRuns_pos (V := LiteralTests.Rel T) (bₙ).rel hd', List.map_ofFn]
    exact relation_occurrences T rs hw h hd
  · have hz := Nat.eq_zero_of_not_pos hd
    have hz' : (bₙ).relDim = 0 := hz
    rw [samplerRuns_zero (V := LiteralTests.Rel T) (bₙ).rel hz',
      samples_rank_zero (firstWidth T,rs) hz]
    simp only [List.map_cons, List.map_nil, Submodule.coe_zero]
    change [((firstIso T) (rowVec (firstWidth T) (List.replicate (firstWidth T) false)))].Perm [0]
    have hzero : rowVec (firstWidth T) (List.replicate (firstWidth T) false) = 0 := by
      funext i
      have hi : i.val < (List.replicate (firstWidth T) false).length := by
        rw [List.length_replicate]
        exact i.isLt
      simp only [rowVec, List.getD_eq_getElem _ _ hi, List.getElem_replicate,
        bitValue_false, Pi.zero_apply]
    simp only [hzero, map_zero, List.Perm.refl]

theorem map_product {A B C D : Type} (f : A → C) (g : B → D)
    (as : List A) (bs : List B) :
    (WangPatchCompiler.product as bs).map (Prod.map f g) =
      List.product (as.map f) (bs.map g) := by
  simp only [WangPatchCompiler.product, List.product, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, Prod.map_apply]

theorem second_runs :
    ((secondArray (count T)).toList.map (interpret eₙ 16)).Perm
      ((List.product (samplerRuns (bₙ).first) (samplerRuns (bₙ).first)).map
        (fun p => coefficientProduct 8 8 p.1 p.2)) := by
  have he := (first_runs T rs hw h).product (first_runs T rs hw h)
  have hp := he.map (fun p : V1 T × V1 T => coefficientProduct 8 8 p.1 p.2)
  rw [← map_product] at hp
  simp only [secondArray, List.toList_toArray, second, NativeCoefficientProduct.first,
    firstRows, rowArray, List.map_map, Function.comp_def, Prod.map_apply] at hp ⊢
  refine (List.Perm.of_eq ?_).trans hp
  apply List.map_congr_left
  rintro ⟨a,c⟩ _
  exact productVector_exact_coefficientProduct eₙ a c

theorem second_sampler_runs :
    ((secondArray (count T)).toList.map (interpret eₙ 16)).Perm
      ((allSeeds (Seeds₂ bₙ)).map (fun p =>
        coefficientProduct 8 8 ((law₁ bₙ).run p.1) ((law₁ bₙ).run p.2))) := by
  let F := (law₁ bₙ).run
  let m := fun p : V1 T × V1 T => coefficientProduct 8 8 p.1 p.2
  let l := allSeeds (Seeds₁ bₙ)
  refine (second_runs T rs hw h).trans ?_
  change ((List.product (l.map F) (l.map F)).map m).Perm
    ((allSeeds (Seeds₂ bₙ)).map (fun p => m (Prod.map F F p)))
  rw [← map_product, List.map_map]
  exact (allSeeds_product (Seeds₁ bₙ) (Seeds₁ bₙ)).map _

end
end HaltingLCS.NativeLiteralSampleOccurrences

#print axioms HaltingLCS.NativeLiteralSampleOccurrences.first_runs
#print axioms HaltingLCS.NativeLiteralSampleOccurrences.relation_runs
#print axioms HaltingLCS.NativeLiteralSampleOccurrences.second_runs
#print axioms HaltingLCS.NativeLiteralSampleOccurrences.second_sampler_runs
