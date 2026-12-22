import GadgetGlobalFidelity
import GadgetCompactStructure

/-! The dense program's live names have a unique source variable in the actual
weighted layout. Dense renumbering preserves the full indexed row payload. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeLocalTemplates

open Finset
open HaltingLCS.LocalWeighted

noncomputable section

variable (L : ℕ) (x : SignedInput)
variable (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
include h hs

local notation "rs" => compileSigned L x
local notation "E" => nativeGlobalEmbedding (signedRels x) x.2
local notation "D" => HaltingLCS.LocalWeighted.layout (signedRels x) x.2

theorem compileActive_has_source (i : Fin (usedNames rs).length) :
    ∃ a : GlobalVar (signedRels x) x.2, E a = activeDecode rs i := by
  have hi : activeDecode rs i ∈ usedNames rs := List.get_mem (usedNames rs) i
  obtain ⟨r,hr,hm⟩ := (mem_usedNames rs (activeDecode rs i)).mp hi
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
  have hp : activeDecode rs i ∈ packetVars ((rs).get j).1 := by
    rw [hj]
    exact List.mem_toFinset.mpr hm
  rw [(compileSigned_global_fidelity L x h hs j).1, Finset.mem_map] at hp
  obtain ⟨a,_,ha⟩ := hp
  exact ⟨a,ha⟩

def nativeActiveNameAt : Fin (usedNames rs).length ↪ GlobalVar (signedRels x) x.2 where
  toFun i := Classical.choose (compileActive_has_source L x h hs i)
  inj' := by
    intro i j hij
    apply (activeDecode rs).injective
    exact (Classical.choose_spec (compileActive_has_source L x h hs i)).symm.trans
      ((congrArg E hij).trans (Classical.choose_spec (compileActive_has_source L x h hs j)))

theorem nativeActiveNameAt_exact (i : Fin (usedNames rs).length) :
    E (nativeActiveNameAt L x h hs i) = activeDecode rs i :=
  Classical.choose_spec (compileActive_has_source L x h hs i)

def nativeCompactRowEquiv :
    Fin (compactRows rs).length ≃ GlobalRow (signedRels x) x.2 :=
  (finCongr (compactRows_length rs)).trans (nativeRowEquiv L x h hs)

theorem nativeCompactRow_fidelity (i : Fin (compactRows rs).length) :
    let src := nativeCompactRowEquiv L x h hs i
    ∃ (a b c : Fin (usedNames rs).length) (rhs : Bool) (mass : Weight),
      (compactRows rs).get i = ((a.val,b.val,c.val,rhs),mass) ∧
      ({a,b,c} : Finset (Fin (usedNames rs).length)).map (nativeActiveNameAt L x h hs) =
        (D).support src ∧
      rhs = (D).rhs src ∧
      ratMass mass = rowWeightRat (signedRels x) x.2 (fun k => ratMass (signedMass x k)) src := by
  let j := i.cast (compactRows_length rs)
  let r := (rs).get j
  have hr : r ∈ rs := List.get_mem rs j
  obtain ⟨a,b,c,hc,hd⟩ := compactRow_exact rs r hr
  have hComp : (compactRows rs).get i = compactOne (usedNames rs) r := by
    simp [compactRows, r, j]
  have hf := compileSigned_global_fidelity L x h hs j
  change packetVars r.1 = ((D).support (nativeCompactRowEquiv L x h hs i)).map E ∧
    r.1.2.2.2 = (D).rhs (nativeCompactRowEquiv L x h hs i) ∧
    ratMass r.2 = rowWeightRat (signedRels x) x.2 (fun k => ratMass (signedMass x k))
      (nativeCompactRowEquiv L x h hs i) at hf
  refine ⟨a,b,c,r.1.2.2.2,r.2,hComp.trans hc,?_,hf.2.1,hf.2.2⟩
  apply Finset.map_injective E
  rw [Finset.map_map]
  have hName : (nativeActiveNameAt L x h hs).trans E = activeDecode rs := by
    ext z
    exact nativeActiveNameAt_exact L x h hs z
  rw [hName, ← hf.1, ← hd]
  simp [packetVars]


theorem sourceSupport_mem_activeImage (r : GlobalRow (signedRels x) x.2)
    (a : GlobalVar (signedRels x) x.2) (ha : a ∈ (D).support r) :
    ∃ i, nativeActiveNameAt L x h hs i = a := by
  obtain ⟨j,rfl⟩ := (nativeCompactRowEquiv L x h hs).surjective r
  obtain ⟨u,v,w,_,_,_,he,_,_⟩ := nativeCompactRow_fidelity L x h hs j
  have hh : a ∈ ({u,v,w} : Finset (Fin (usedNames rs).length)).map
      (nativeActiveNameAt L x h hs) := he.symm ▸ ha
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
  exact ⟨i,hi⟩


theorem nativeCompactRow_width_three (i : Fin (compactRows rs).length) :
    (packetVars ((compactRows rs).get i).1).card = 3 := by
  obtain ⟨a,b,c,rhs,mass,hr,he,_,_⟩ := nativeCompactRow_fidelity L x h hs i
  have hh : ({a,b,c} : Finset (Fin (usedNames rs).length)).card = 3 := by
    rw [← Finset.card_map (f := nativeActiveNameAt L x h hs), he]
    exact HaltingLCS.LocalWeighted.support_card _ _ _
  rw [hr]
  have hID : packetVars (a.val,b.val,c.val,rhs) =
    ({a,b,c} : Finset (Fin (usedNames rs).length)).map Fin.valEmbedding := by
    simp [packetVars, Fin.valEmbedding]
  change (packetVars (a.val,b.val,c.val,rhs)).card = 3
  rw [hID, Finset.card_map]
  exact hh

end
end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.nativeActiveNameAt
#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactRow_fidelity

#print axioms HaltingLCS.NativeLocalTemplates.sourceSupport_mem_activeImage
#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactRow_width_three
