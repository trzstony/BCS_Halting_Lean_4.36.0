import NativeMIPVerifierTable
import NativeMIPFairMerge

set_option autoImplicit false
namespace HaltingLCS.NativeMIPFairGame

open MIPRE NativeMIPVerifierCode
open scoped BigOperators

noncomputable section
variable (V : Verifier) (w : Input)

abbrev nQuestion := nX (data V w) + 1
abbrev nAnswer := nA (data V w) + 1
abbrev seedType := Fin (seedCount V w)
abbrev GType := MIPRE.Game (Fin (nQuestion V w)) (Fin (nQuestion V w))
  (Fin (nAnswer V w)) (Fin (nAnswer V w))

private theorem branchList :
    seeds (data V w) = List.ofFn (fun i : seedType V w => branch V (w,i.val)) := by
  apply List.ext_getElem
  · simp [seeds,data]
  · intro i hi hj
    simp [seeds,data]

theorem score_eq_game (G : GType V w)
    (mass : ∀ x y, G.μ x y =
      (∑ i : seedType V w, (branchGameData (data V w) (branch V (w,i.val))).game.μ x y)
        / seedCount V w)
    (same : ∀ (i : seedType V w) x y a b,
      0 < (branchGameData (data V w) (branch V (w,i.val))).game.μ x y →
      (branchGameData (data V w) (branch V (w,i.val))).game.D x y a b = G.D x y a b)
    (s : S (data V w)) :
    score (data V w) s = (NativeMIPFairMerge.onGame (H := G) s).value := by
  let H (i : seedType V w) := (branchGameData (data V w) (branch V (w,i.val))).game
  let t : TensorProductStrategy G := NativeMIPFairMerge.onGame s
  have hh := NativeMIPFairMerge.value_merge (G := G) H (by simpa [H] using mass) same t
  rw [hh,score,branchList, List.map_ofFn]
  simp only [List.length_ofFn, Fintype.card_fin, List.sum_ofFn]
  rfl

theorem value_eq_game (G : GType V w)
    (mass : ∀ x y, G.μ x y =
      (∑ i : seedType V w, (branchGameData (data V w) (branch V (w,i.val))).game.μ x y)
        / seedCount V w)
    (same : ∀ (i : seedType V w) x y a b,
      0 < (branchGameData (data V w) (branch V (w,i.val))).game.μ x y →
      (branchGameData (data V w) (branch V (w,i.val))).game.D x y a b = G.D x y a b) :
    value (data V w) = quantumValue G := by
  rw [value,quantumValue, ← sSup_range, ← sSup_range]
  congr 1
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨NativeMIPFairMerge.onGame s, (score_eq_game V w G mass same s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨NativeMIPFairMerge.onGame s, score_eq_game V w G mass same _⟩

end
end HaltingLCS.NativeMIPFairGame

#print axioms HaltingLCS.NativeMIPFairGame.value_eq_game
