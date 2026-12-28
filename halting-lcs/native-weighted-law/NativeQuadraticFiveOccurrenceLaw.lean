import NativeQuadraticSampleOccurrences
import NativeQuadraticFiveFidelity
import NativeQuadraticEmissionWeights

set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false

/-! Exact occurrence permutations between each native family and the
basis-parametric checked literal law. -/

namespace HaltingLCS.NativeQuadraticFiveOccurrenceLaw

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSRootWords HaltingGroupWitness
open HaltingLCSExtendTable
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeQuadraticDense (tileEquiv)
open HaltingLCS.NativeLiteralFiveEmission (WireWord WeightedWord Layout layout fixedList mulProto permProto literalComm commProto)
open HaltingLCS.NativeQuadraticBasisBridge
open HaltingLCS.NativeQuadraticSampleOccurrences
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeCoefficientProduct HaltingLCS.NativeRelationSamples

noncomputable section

variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ r ∈ rs, r.length = firstWidth T) (h : CorrectRows T rs)
variable (r : ℕ) (hr : 4 < r)
local notation "Bₙ" => nativeBases T rs hw h
local notation "Pₙ" => prepared (count T,rs)
local notation "Eₙ" => tileEquiv T.length
attribute [local irreducible] NativeWordArrays.words rows

def canonicalBranch (b : Bases (A T) (actualRel T)) (f : Family) : List WireWord :=
  (allSeeds (Seeds r hr (SeedsR b) (Seeds₁ b) (Seeds₂ b) f)).map
    (fun s => wireWord T r hr b ⟨f,s⟩)

private theorem productMap {X Y Z : Type} (f : X × Y → Z) (l : List X) (k : List Y) :
    (List.product l k).map f = l.flatMap (fun a => k.map (fun b => f (a,b))) := by
  simp only [List.product, List.map_flatMap, List.map_map, Function.comp_def]

private theorem productMapPair {A B C D : Type} (f : A → C) (g : B → D) (l : List A) (k : List B) :
    List.product (l.map f) (k.map g) = (List.product l k).map (Prod.map f g) :=
  (map_product f g l k).symm

private theorem mapPairPerm {A B C D : Type} {xs : List A} {ys : List B}
    {as : List C} {bs : List D} (f : A → C) (g : B → D)
    (hf : (xs.map f).Perm as) (hg : (ys.map g).Perm bs) :
    ((List.product xs ys).map (Prod.map f g)).Perm (List.product as bs) := by
  exact (List.Perm.of_eq (map_product f g xs ys)).trans (hf.product hg)

private theorem relBranches :
    (relBranch Pₙ).Perm (canonicalBranch T r hr Bₙ .rel) := by
  let F := fun a : V1 (A T) => (relWord (i0 r hr) (i1 r hr) (h01 r hr) a.val).map
    (Prod.map (rawWire T r hr) id)
  have hp := (relation_runs T rs hw h).map F
  simp only [List.map_map, Function.comp_def] at hp
  refine (List.Perm.of_eq ?_).trans (hp.trans (List.Perm.of_eq ?_))
  · apply List.map_congr_left
    intro a _
    exact rel_template_exact T r hr a
  · simp only [samplerRuns, List.map_map, Function.comp_def]
    change ((allSeeds (SeedsR Bₙ)).map (fun a => F ((lawR Bₙ).run a).val)) = _
    change _ = (allSeeds (SeedsR Bₙ)).map (fun a => wireWord T r hr Bₙ ⟨.rel,a⟩)
    apply List.map_congr_left
    intro a _
    rw [wireWord_rawMap]
    rfl

private theorem tableBranches (b : Bases (A T) (actualRel T)) :
    (tableBranch (layout r hr) Pₙ).Perm (canonicalBranch T r hr b .table) := by
  apply List.Perm.of_eq
  simp only [tableBranch, layout, List.map_map, Function.comp_def, canonicalBranch]
  change ((allSeeds (TablePattern r)).map _) = (allSeeds (TablePattern r)).map _
  apply List.map_congr_left
  intro p _
  rw [wireWord_rawMap]
  rcases p with ⟨g,k⟩ | q
  · exact table_template_exact T r hr (.inl (g,k))
  · exact table_template_exact T r hr (.inr q)

private theorem firstCarrier :
    ((NativeQuadraticWire.first (count T)).map (interpret Eₙ 2)).Perm
      ((allSeeds (Seeds₁ Bₙ)).map (law₁ Bₙ).run) :=
  first_runs T rs hw h

private theorem mulBranches :
    (mulBranch (layout r hr) Pₙ).Perm (canonicalBranch T r hr Bₙ .mul) := by
  let raw := NativeQuadraticWire.first (count T)
  let seeds := allSeeds (Seeds₁ Bₙ)
  let pat := allSeeds (Chain r hr)
  let E := interpret Eₙ 2
  let F := fun p : Chain r hr × V1 (A T) × V1 (A T) =>
    (chainWord p.1.val.1 p.1.val.2.1 p.1.val.2.2 p.1.property.1 p.1.property.2.1 p.1.property.2.2
      p.2.1.val p.2.2.val).map (Prod.map (rawWire T r hr) id)
  let out := fun p : Chain r hr × Seeds₁ Bₙ × Seeds₁ Bₙ => wireWord T r hr Bₙ ⟨.mul,p⟩
  have hc := firstCarrier T rs hw h
  have hp0 := mapPairPerm E E hc hc
  have hp1 : (pat.map id).Perm pat := List.Perm.of_eq (List.map_id pat)
  have hp := mapPairPerm id (Prod.map E E) hp1 hp0
  have hperm := hp.map F
  have hcar : (List.product pat (List.product seeds seeds)).Perm (allSeeds (Chain r hr × Seeds₁ Bₙ × Seeds₁ Bₙ)) :=
    ((allSeeds_product (Seeds₁ Bₙ) (Seeds₁ Bₙ)).product_left pat).trans
      (allSeeds_product (Chain r hr) (Seeds₁ Bₙ × Seeds₁ Bₙ))
  have hl : (mulBranch (layout r hr) Pₙ) =
      ((List.product pat (List.product raw raw)).map (Prod.map id (Prod.map E E))).map F := by
    calc
      _ = (List.product pat (List.product raw raw)).map
          (fun p => literalMul (mulProto p.1) (count T) p.2.1 p.2.2) := by
        rw [productMap]
        simp only [mulBranch, layout, List.flatMap_map]
        rfl
      _ = _ := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨p,a,c⟩ _
        exact mul_template_exact T r hr p a c
  have hc' : ((List.product pat (List.product (seeds.map (law₁ Bₙ).run)
      (seeds.map (law₁ Bₙ).run))).map F) = (List.product pat (List.product seeds seeds)).map out := by
    rw [productMapPair, ← List.map_id pat, productMapPair, List.map_map]
    simp only [List.map_id]
    apply List.map_congr_left
    rintro ⟨p,a,c⟩ _
    rw [show out (p,a,c) = _ from wireWord_rawMap T r hr Bₙ ⟨.mul,(p,a,c)⟩]
    rfl
  rw [hl]
  exact hperm.trans ((List.Perm.of_eq hc').trans (hcar.map out))

#print axioms relBranches
#print axioms tableBranches
#print axioms mulBranches

private theorem permBranches :
    (permBranch (layout r hr) Pₙ).Perm (canonicalBranch T r hr Bₙ .perm) := by
  let raw := NativeQuadraticWire.first (count T)
  let seeds := allSeeds (Seeds₁ Bₙ)
  let pat := allSeeds (Permutations r × Root r hr)
  let F := fun p : (Permutations r × Root r hr) × V1 (A T) =>
    (relabelWord p.1.1 p.1.2.val.1 p.1.2.val.2 p.1.2.property p.2.val).map
      (Prod.map (rawWire T r hr) id)
  let out := fun p : (Permutations r × Root r hr) × Seeds₁ Bₙ => wireWord T r hr Bₙ ⟨.perm,p⟩
  have hcar : (List.product pat seeds).Perm (allSeeds ((Permutations r × Root r hr) × Seeds₁ Bₙ)) :=
    allSeeds_product _ _
  have hp0 : (pat.map id).Perm pat := List.Perm.of_eq (List.map_id pat)
  have hp := (mapPairPerm id (interpret Eₙ 2) hp0 (firstCarrier T rs hw h)).map F
  have hl : permBranch (layout r hr) Pₙ =
      ((List.product pat raw).map (Prod.map id (interpret Eₙ 2))).map F := by
    calc
      _ = (List.product pat raw).map (fun p => literalPerm (permProto p.1) (count T) p.2) := by
        rw [productMap]
        simp only [permBranch, layout, List.flatMap_map]
        rfl
      _ = _ := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨p,a⟩ _
        exact perm_template_exact T r hr p a
  have hc' : (List.product pat (seeds.map (law₁ Bₙ).run)).map F =
      (List.product pat seeds).map out := by
    rw [← List.map_id pat, productMapPair, List.map_map]
    simp only [List.map_id]
    apply List.map_congr_left
    rintro ⟨p,a⟩ _
    rw [show out (p,a) = _ from wireWord_rawMap T r hr Bₙ ⟨.perm,(p,a)⟩]
    rfl
  rw [hl]
  exact hp.trans ((List.Perm.of_eq hc').trans (hcar.map out))

private theorem commBranches :
    (commBranch (layout r hr) Pₙ).Perm (canonicalBranch T r hr Bₙ .comm) := by
  let raw := (NativeQuadraticWire.secondArray (count T)).toList
  let seeds := allSeeds (Seeds₂ Bₙ)
  let pat := allSeeds (Compat r hr)
  let E := interpret Eₙ 4
  let C := fun p : Seeds₂ Bₙ => coefficientProduct 2 2 ((law₁ Bₙ).run p.1) ((law₁ Bₙ).run p.2)
  let F := fun p : Compat r hr × V2 (A T) × V2 (A T) =>
    (compatibleWord p.1.val.1.val.1 p.1.val.1.val.2 p.1.val.2.val.1 p.1.val.2.val.2
      p.1.val.1.property p.1.val.2.property p.2.1.val p.2.2.val).map (Prod.map (rawWire T r hr) id)
  let out := fun p : Compat r hr × Seeds₂ Bₙ × Seeds₂ Bₙ => wireWord T r hr Bₙ ⟨.comm,p⟩
  have hc := second_sampler_runs T rs hw h
  have hp0 := mapPairPerm E E hc hc
  have hp1 : (pat.map id).Perm pat := List.Perm.of_eq (List.map_id pat)
  have hp := (mapPairPerm id (Prod.map E E) hp1 hp0).map F
  have hcar : (List.product pat (List.product seeds seeds)).Perm (allSeeds (Compat r hr × Seeds₂ Bₙ × Seeds₂ Bₙ)) :=
    ((allSeeds_product (Seeds₂ Bₙ) (Seeds₂ Bₙ)).product_left pat).trans
      (allSeeds_product (Compat r hr) (Seeds₂ Bₙ × Seeds₂ Bₙ))
  have hl : commBranch (layout r hr) Pₙ =
      ((List.product pat (List.product raw raw)).map (Prod.map id (Prod.map E E))).map F := by
    calc
      _ = (List.product pat (List.product raw raw)).map (fun p => literalComm (commProto p.1) p.2.1 p.2.2) := by
        rw [productMap]
        simp only [commBranch, layout, List.flatMap_map]
        rfl
      _ = _ := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨p,a,c⟩ hp
        rw [List.pair_mem_product] at hp
        have hab := List.pair_mem_product.mp hp.2
        have hwidth := (NativeQuadraticWire.secondArray_dimensions (count T)).2
        exact comm_template_exact T r hr p a c (hwidth _ hab.1) (hwidth _ hab.2)
  have hc' : (List.product pat (List.product (seeds.map C) (seeds.map C))).map F =
      (List.product pat (List.product seeds seeds)).map out := by
    rw [productMapPair, ← List.map_id pat, productMapPair, List.map_map]
    simp only [List.map_id]
    apply List.map_congr_left
    rintro ⟨p,a,c⟩ _
    rw [show out (p,a,c) = _ from wireWord_rawMap T r hr Bₙ ⟨.comm,(p,a,c)⟩]
    rfl
  rw [hl]
  exact hp.trans ((List.Perm.of_eq hc').trans (hcar.map out))

theorem nativeBranch_perm (f : Family) :
    (match f with
    | .rel => relBranch Pₙ
    | .table => tableBranch (layout r hr) Pₙ
    | .comm => commBranch (layout r hr) Pₙ
    | .mul => mulBranch (layout r hr) Pₙ
    | .perm => permBranch (layout r hr) Pₙ).Perm
      (canonicalBranch T r hr Bₙ f) := by
  cases f
  · exact relBranches T rs hw h r hr
  · exact tableBranches T rs r hr Bₙ
  · exact commBranches T rs hw h r hr
  · exact mulBranches T rs hw h r hr
  · exact permBranches T rs hw h r hr

theorem weighted_perm {l k : List WireWord} (hp : l.Perm k) :
    (weighted l).Perm (weighted k) := by
  have hlen := hp.length_eq
  simpa only [weighted, hlen] using hp.map (fun a => (a,1,5*k.length))

theorem canonical_weight (b : Bases (A T) (actualRel T)) (f : Family) (z : Seeds r hr (SeedsR b) (Seeds₁ b) (Seeds₂ b) f) :
    rationalWeight (wireWord T r hr b ⟨f,z⟩, 1, 5*(canonicalBranch T r hr b f).length) =
      weight b r hr ⟨f,z⟩ := by
  simp only [rationalWeight, canonicalBranch, allSeeds, List.length_map, List.length_ofFn,
    weight, seedWeight, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]

def canonicalWeighted (b : Bases (A T) (actualRel T)) : List WeightedWord :=
  weighted (canonicalBranch T r hr b .rel) ++ weighted (canonicalBranch T r hr b .table) ++
    weighted (canonicalBranch T r hr b .comm) ++ weighted (canonicalBranch T r hr b .mul) ++
    weighted (canonicalBranch T r hr b .perm)

theorem nativeWeighted_perm :
    (emitFive (layout r hr) Pₙ).Perm (canonicalWeighted T r hr Bₙ) := by
  have h₁ := weighted_perm (nativeBranch_perm T rs hw h r hr .rel)
  have h₂ := weighted_perm (nativeBranch_perm T rs hw h r hr .table)
  have h₃ := weighted_perm (nativeBranch_perm T rs hw h r hr .comm)
  have h₄ := weighted_perm (nativeBranch_perm T rs hw h r hr .mul)
  have h₅ := weighted_perm (nativeBranch_perm T rs hw h r hr .perm)
  exact (((h₁.append h₂).append h₃).append h₄).append h₅

theorem nativeWeighted_expect (cost : WireWord → ℚ) :
    ((emitFive (layout r hr) Pₙ).map (fun w => rationalWeight w * cost w.1)).sum =
      ((canonicalWeighted T r hr Bₙ).map (fun w => rationalWeight w * cost w.1)).sum :=
  ((nativeWeighted_perm T rs hw h r hr).map _).sum_eq

#print axioms nativeBranch_perm
#print axioms canonical_weight
#print axioms nativeWeighted_perm
#print axioms nativeWeighted_expect

end
end HaltingLCS.NativeQuadraticFiveOccurrenceLaw
