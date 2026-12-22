import GadgetMassFidelity

/-! Probability validity is discharged from the literal input masses, so
the exact final serializer does not need a separate well-formed-output
premise. -/
set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

open HaltingLCS.LocalWord

def ValidMass (x : Weight) : Prop := 0 < x.2 ∧ x.1 ≤ x.2

theorem templateRows_pos (p : List ℕ) : 0 < (templateRows p).length := by
  simp only [templateRows, List.length_map]
  exact List.length_pos_of_mem ((supportedRows p).covers (.inr (.inl .s, 0)))

theorem renderWeighted_valid (scope d : ℕ) (w : List ℕ) (u : Weight)
    (hd : 0 < d) (hu : ValidMass u) :
    ∀ r ∈ renderWeighted d (templateRows (equalityPattern w)) (scope,w,u), ValidMass r.2 := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  have hn := Nat.mul_pos hd (templateRows_pos (equalityPattern w))
  exact ⟨Nat.mul_pos hu.1 hn, hu.2.trans (Nat.le_mul_of_pos_right u.2 hn)⟩

theorem markerWeighted_valid (x : NumRow × Weight) (h : x ∈ markerWeighted) : ValidMass x.2 := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  norm_num [ValidMass, markerRows_count]

theorem compileSigned_valid (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hv : ∀ y ∈ x.1, ValidMass y.2) :
    ∀ r ∈ compileSigned L x, ValidMass r.2 := by
  rw [compileSigned_occurrences L x h hs]
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨y,hy,hr⟩ := List.mem_flatMap.mp hr
      have hy' : y.1 ∈ (splitInput x).1 := List.fst_mem_of_mem_zipIdx hy
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hy'
      have hv' : ValidMass y.1.2 := by
        rw [← he]
        exact hv p hp
      exact renderWeighted_valid y.2 2 y.1.1 y.1.2 (by decide) hv' _ hr
    · exact renderWeighted_valid _ 4 _ (1,1) (by decide) (by norm_num [ValidMass]) _ hr
  · exact markerWeighted_valid _ hr

end HaltingLCS.NativeLocalTemplates
