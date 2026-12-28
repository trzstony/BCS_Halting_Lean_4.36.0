import NativeRevisionGenericBackend

/-! Every actual encoded occurrence list determines its own finite
semantic alphabet of used wire names. No alternate selected relation list,
deduplication of occurrences, or weights enters this identification. -/
namespace HaltingLCS.NativeQuadraticEncodedFidelity
open HaltingLCS.NativeLocalTemplates
open HaltingLCS.NativeRevisionGenericBackend
open HaltingLCS.LocalWeighted.Rename (signedName)

noncomputable section
variable {Z : Type} [DecidableEq Z] (z : EncodedInput Z)

def used : Finset Z :=
  ((z.1.flatMap (fun y => y.1.map Prod.fst)) ++ z.2.map Prod.fst).toFinset

abbrev Names := ↥(used z)

def wire : Names z ↪ Z := ⟨Subtype.val,Subtype.val_injective⟩

theorem relation_name_mem (i : Fin z.1.length) (a : Z × Bool) (ha : a ∈ (z.1.get i).1) :
    a.1 ∈ used z := by
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨z.1.get i,List.get_mem _ _,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

theorem marker_name_mem (a : Z × Bool) (ha : a ∈ z.2) :
    a.1 ∈ used z := by
  apply List.mem_toFinset.mpr
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

def liftWord (w : EncodedWord Z) (h : ∀ a ∈ w, a.1 ∈ used z) : EncodedWord (Names z) :=
  w.attach.map (fun a => (⟨a.val.1,h a.val a.property⟩,a.val.2))

theorem liftWord_exact (w : EncodedWord Z) (h : ∀ a ∈ w, a.1 ∈ used z) :
    (liftWord z w h).map (signedName (wire z)) = w := by
  simp only [liftWord,List.map_map,Function.comp_def,signedName,wire,Function.Embedding.coeFn_mk,Prod.eta]
  exact List.attach_map_subtype_val _

def rels (i : Fin z.1.length) : EncodedWord (Names z) :=
  liftWord z (z.1.get i).1 (relation_name_mem z i)

def marker : EncodedWord (Names z) := liftWord z z.2 (marker_name_mem z)

def weights (i : Fin z.1.length) : ℚ := ratMass (z.1.get i).2

theorem rels_exact (i : Fin z.1.length) :
    (rels z i).map (signedName (wire z)) = (z.1.get i).1 := liftWord_exact z _ _

theorem marker_exact :
    (marker z).map (signedName (wire z)) = z.2 := liftWord_exact z _ _

theorem rels_length (i : Fin z.1.length) : (rels z i).length = (z.1.get i).1.length := by
  rw [← rels_exact z i,List.length_map]

theorem marker_length : (marker z).length = z.2.length := by
  rw [← marker_exact z,List.length_map]

/-- Exact backend certificate on the actual weighted encoded list, with
identity equivalence of relator occurrence indices. -/
def certificate (enc : Z ↪ List Bool) (L : ℕ)
    (hLen : ∀ y ∈ (digitize enc z).1, 2 * y.1.length ≤ L)
    (hMarkLen : 4 * (digitize enc z).2.length + 3 ≤ L)
    (hValid : ∀ y ∈ (digitize enc z).1, ValidMass y.2)
    (hPos : ∀ i, 0 < weights z i) :
    BackendFidelity (rels z) (marker z) (weights z) L (digitize enc z) :=
  fidelity_of_encoding (wire z) enc z (rels z) (marker z) (weights z)
    (Equiv.refl _) (rels_exact z) (marker_exact z) (fun _ => rfl)
    L hLen hMarkLen hValid hPos

#print axioms certificate
end
end HaltingLCS.NativeQuadraticEncodedFidelity
