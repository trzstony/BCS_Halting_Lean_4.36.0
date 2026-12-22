import NativeCodeWeightedJoin

/-! Name renaming commutes with the actual list-producing join, including
each rational weight and the marker. No normalization or deduplication
is built into the renaming. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeCodeWeightedJoin

variable {A B : Type} (f : A → B)

def renameWord (w : Word A) : Word B :=
  w.map (Prod.map f id)

def renameRow (r : WeightedRow A) : WeightedRow B :=
  (renameWord f r.1,r.2)

def renameRows (r : Rows A) : Rows B := r.map (renameRow f)

def renameRoot (r : RootLaws A) : RootLaws B :=
  (renameRows f r.1,renameRows f r.2)

def renameInput (p : Input A) : Input B :=
  (renameRows f p.1,p.2.1.map (renameRoot f),renameWord f p.2.2)

def renameOutput (p : EncodedInput A) : EncodedInput B :=
  (renameRows f p.1,renameWord f p.2)

theorem rename_scale (k : ℕ) (r : Rows A) :
    renameRows f (scaleRows (k,r)) = scaleRows (k,renameRows f r) := by
  simp only [renameRows,scaleRows,List.map_map,Function.comp_def]
  rfl

theorem rename_rootBlock (k : ℕ) (r : RootLaws A) :
    renameRows f (rootBlock (k,r)) = rootBlock (k,renameRoot f r) := by
  simp only [renameRows,rootBlock,List.map_append]
  change renameRows f (scaleRows (k,r.1)) ++ renameRows f (scaleRows (k,r.2)) =
    scaleRows (k,renameRows f r.1) ++ scaleRows (k,renameRows f r.2)
  rw [rename_scale,rename_scale]

theorem rename_rootRows (k : ℕ) (r : List (RootLaws A)) :
    renameRows f (rootRows (k,r)) = rootRows (k,r.map (renameRoot f)) := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    change renameRows f (rootBlock (k,x) ++ rootRows (k,xs)) =
      rootBlock (k,renameRoot f x) ++ rootRows (k,xs.map (renameRoot f))
    rw [show renameRows f (rootBlock (k,x) ++ rootRows (k,xs)) =
      renameRows f (rootBlock (k,x)) ++ renameRows f (rootRows (k,xs)) from List.map_append]
    rw [rename_rootBlock,ih]

theorem rename_assemble (p : Input A) :
    renameOutput f (assemble p) = assemble (renameInput f p) := by
  rcases p with ⟨literal,roots,mark⟩
  unfold renameOutput assemble renameInput
  simp only [List.length_map]
  have happ : renameRows f (scaleRows (2,literal) ++ rootRows (4*roots.length,roots)) =
      renameRows f (scaleRows (2,literal)) ++ renameRows f (rootRows (4*roots.length,roots)) :=
    List.map_append
  rw [happ,rename_scale,rename_rootRows]

theorem expect_rename (r : Rows A) (cost : Word B → ℚ) :
    expect cost (renameRows f r) = expect (cost ∘ renameWord f) r := by
  simp only [expect,renameRows,renameRow,List.map_map,Function.comp_def,value]

end HaltingLCS.NativeCodeWeightedJoin

#print axioms HaltingLCS.NativeCodeWeightedJoin.rename_assemble
#print axioms HaltingLCS.NativeCodeWeightedJoin.expect_rename
