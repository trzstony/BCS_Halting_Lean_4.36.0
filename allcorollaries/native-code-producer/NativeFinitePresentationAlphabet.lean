import NativeJoinedRenaming

/-! A finite alphabet can be interpreted directly from the serialized
relator and marker words. This change of type keeps every occurrence
and every weight intact, even if names occur repeatedly. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace HaltingLCS.NativeFinitePresentationAlphabet

open NativeCodeWeightedJoin (EncodedInput Rows Word renameWord)

variable {A : Type} (x : EncodedInput A)

def supportNames : List A :=
  x.2.map Prod.fst ++ x.1.flatMap (fun r => r.1.map Prod.fst)

abbrev Alphabet := {a : A // a ∈ supportNames x}

instance [DecidableEq A] : Fintype (Alphabet x) :=
  Fintype.ofFinset (p := {a | a ∈ supportNames x}) (supportNames x).toFinset
    (fun _ => List.mem_toFinset)

theorem marker_supported (a : A × Bool) (ha : a ∈ x.2) : a.1 ∈ supportNames x :=
  List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) ha)

theorem row_supported (r : NativeCodeWeightedJoin.WeightedRow A) (hr : r ∈ x.1)
    (a : A × Bool) (ha : a ∈ r.1) : a.1 ∈ supportNames x :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem (f := Prod.fst) ha⟩)

def liftWord (w : Word A) (h : ∀ a ∈ w, a.1 ∈ supportNames x) : Word (Alphabet x) :=
  w.pmap (fun a ha => (⟨a.1,ha⟩,a.2)) h

theorem liftWord_restore (w : Word A) (h : ∀ a ∈ w, a.1 ∈ supportNames x) :
    renameWord Subtype.val (liftWord x w h) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (a.1,a.2) :: renameWord Subtype.val
      (liftWord x w (fun b hb => h b (List.mem_cons_of_mem _ hb))) = a :: w
    rw [ih]

def liftRows : Rows (Alphabet x) :=
  x.1.pmap (fun r hr => (liftWord x r.1 (row_supported x r hr),r.2)) (fun _ h => h)

def liftMarker : Word (Alphabet x) :=
  liftWord x x.2 (marker_supported x)

theorem liftMarker_restore : renameWord Subtype.val (liftMarker x) = x.2 :=
  liftWord_restore x _ _

theorem liftRows_length : (liftRows x).length = x.1.length :=
  List.length_pmap

theorem liftRows_restore : NativeCodeWeightedJoin.renameRows Subtype.val (liftRows x) = x.1 := by
  unfold NativeCodeWeightedJoin.renameRows liftRows
  rw [List.map_pmap]
  calc
    _ = x.1.pmap (P := fun a => a ∈ x.1) (fun r _ => r) (fun _ h => h) := by
      apply List.pmap_congr_left
      intro r _ h _
      exact Prod.ext (liftWord_restore x _ _) rfl
    _ = x.1 := (List.pmap_eq_map _).trans (List.map_id _)

theorem liftRows_at (i : Fin (liftRows x).length) :
    NativeCodeWeightedJoin.renameRow Subtype.val ((liftRows x).get i) =
      x.1.get (i.cast (liftRows_length x)) := by
  let j := i.cast (liftRows_length x)
  let d : NativeCodeWeightedJoin.WeightedRow A := ([],(0,1))
  have h := congrArg (fun r : Rows A => r.getD i.val d) (liftRows_restore x)
  have hi : i.val < (NativeCodeWeightedJoin.renameRows Subtype.val (liftRows x)).length :=
    (List.length_map _).symm ▸ i.isLt
  have hj : i.val < x.1.length := j.isLt
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
  simpa only [NativeCodeWeightedJoin.renameRows, List.getElem_map, List.get_eq_getElem, Fin.val_cast] using h

end HaltingLCS.NativeFinitePresentationAlphabet

#print axioms HaltingLCS.NativeFinitePresentationAlphabet.liftWord_restore

#print axioms HaltingLCS.NativeFinitePresentationAlphabet.liftRows_restore
