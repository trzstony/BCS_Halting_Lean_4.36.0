import NativeGeneralComparisonCatalogueAndMasks
import NativeActualComparisonColumns

/-! Specialize the numerical word-cost expansion to the exact matrices
of a charted test. This does not construct or alter any executable
packets; the concrete core transport can supply their equality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open CVYBase (Bits pulledMask)
open HaltingLCSCodeView (Views CombinedTest combinedAlice combinedBob)
open HaltingLCSCodeRelations (maskLetter namedComparisonWord)
open CVYFullWordWalk (Word)
open NativeActualComparisonChart (coordinateIso numericMap pulledMask_numeric)
open NativeCodeFourierWords (Name tag rowOf)
open NativeCodeFourierTickets (packetWord_exact)
open scoped BigOperators

noncomputable section

private theorem renameWord_append {A B : Type} (f : A → B) (x y : Word A) :
    renameWord f (x ++ y) = renameWord f x ++ renameWord f y := by simp [renameWord]

private theorem renameMaskLetter {I J A B : Type}
    [Fintype I] [Fintype J]
    (E : Bits I ≃ₗ[ZMod 2] Bits J) (f : A → B)
    (tagA : {a : Bits I // a ≠ 0} → A) (tagB : {b : Bits J // b ≠ 0} → B)
    (hTag : ∀ a ha, f (tagA ⟨a,ha⟩) = tagB ⟨E a,fun h => ha
      (E.injective (h.trans E.map_zero.symm))⟩)
    (p : Bits I) (sgn : Bool) :
    renameWord f (maskLetter tagA p sgn) = maskLetter tagB (E p) sgn := by
  by_cases hp : p = 0
  · rw [hp,E.map_zero]
    simp [maskLetter,renameWord]
  · have he : E p ≠ 0 := fun h => hp (E.injective (h.trans E.map_zero.symm))
    simp only [maskLetter,dite_eq_right hp,dite_eq_right he,renameWord,List.map_cons,List.map_nil]
    exact congrArg (fun a => [(a,sgn)]) (hTag p hp)

variable {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {k m s : ℕ} {V : Views k R} (C : Chart F s V)
variable (aCode : AQuestion F k m s R ↪ ℕ) (bCode : BobQuestion F k m s ↪ ℕ)

def typedPacketCore (budget : ℕ) (t : CombinedTest V F m s) : PacketCore :=
  let a := combinedAlice V t
  let b := combinedBob V t
  ((aCode a,bCode b),(budget,checkWidth C t,leftWidth C a,rightWidth C b),
    (NativeCodePulledMasks.columns (numericMap (leftCompare C t) (leftIndex C a) (checkIndex C t)),
      NativeCodePulledMasks.columns (numericMap (rightCompare C t) (rightIndex C b) (checkIndex C t))))

theorem typedPacketCore_word (budget : ℕ) (t : CombinedTest V F m s)
    (w : Bits (IxW C t)) (a : Bits (IxA C (combinedAlice V t)))
    (b : Bits (IxB C (combinedBob V t))) :
    rawDrawWord (typedPacketCore C aCode bCode budget t)
      (maskTuple (checkIndex C t) (leftIndex C (combinedAlice V t))
        (rightIndex C (combinedBob V t)) (w,a,b)) =
      renameWord (nameWire C aCode bCode) (fourierWord C ⟨t,w,a,b⟩) := by
  let E₁ := coordinateIso (checkIndex C t)
  let E₂ := coordinateIso (leftIndex C (combinedAlice V t))
  let E₃ := coordinateIso (rightIndex C (combinedBob V t))
  let aID := aCode (combinedAlice V t)
  let bID := bCode (combinedBob V t)
  let L := numericMap (leftCompare C t) (leftIndex C (combinedAlice V t)) (checkIndex C t)
  let R := numericMap (rightCompare C t) (rightIndex C (combinedBob V t)) (checkIndex C t)
  change (NativeCodeFourierTickets.packDraw (((aID,bID),
    (budget,checkWidth C t,leftWidth C (combinedAlice V t),rightWidth C (combinedBob V t)),
    (NativeCodePulledMasks.columns L,NativeCodePulledMasks.columns R),(1,1)),
    ((rowOf (E₁ w),rowOf (E₂ a),rowOf (E₃ b)),1,1))).1 = _
  rw [packetWord_exact]
  have hl : pulledMask L (E₁ w) = E₂ (pulledMask (leftCompare C t) w) :=
    pulledMask_numeric _ _ _ _
  have hr : pulledMask R (E₁ w) = E₃ (pulledMask (rightCompare C t) w) :=
    pulledMask_numeric _ _ _ _
  rw [hl,hr]
  change namedComparisonWord (tag false aID) (tag true bID) _ _ _ _ =
    renameWord (nameWire C aCode bCode) (namedComparisonWord
      (leftTag C (combinedAlice V t)) (rightTag C (combinedBob V t))
      (pulledMask (leftCompare C t) w) a (pulledMask (rightCompare C t) w) b)
  have hleft (p : Bits (IxA C (combinedAlice V t))) (sgn : Bool) :
      renameWord (nameWire C aCode bCode) (maskLetter (leftTag C (combinedAlice V t)) p sgn) =
        maskLetter (tag false aID) (E₂ p) sgn :=
    renameMaskLetter E₂ _ _ _ (fun _ _ => rfl) _ _
  have hright (p : Bits (IxB C (combinedBob V t))) (sgn : Bool) :
      renameWord (nameWire C aCode bCode) (maskLetter (rightTag C (combinedBob V t)) p sgn) =
        maskLetter (tag true bID) (E₃ p) sgn :=
    renameMaskLetter E₃ _ _ _ (fun _ _ => rfl) _ _
  simp only [namedComparisonWord,renameWord_append,hleft,hright,map_add]

private theorem paired_expect {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 x : A × B, f x) = 𝔼 a : A, 𝔼 b : B, f (a,b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem typedPacketCore_cost (budget : ℕ) (t : CombinedTest V F m s) (f : Word Name → ℝ)
    (h : 2^(checkWidth C t + leftWidth C (combinedAlice V t) +
      rightWidth C (combinedBob V t)) ≤ budget) :
    packetCost (typedPacketCore C aCode bCode budget t) f =
      (𝔼 w : Bits (IxW C t), 𝔼 a : Bits (IxA C (combinedAlice V t)),
        𝔼 b : Bits (IxB C (combinedBob V t)),
          f (renameWord (nameWire C aCode bCode) (fourierWord C ⟨t,w,a,b⟩))) := by
  rw [packetCost_admitted (typedPacketCore C aCode bCode budget t) f h]
  let H : NativeCodeMaskDraws.Draw → ℝ := fun d =>
    f (rawDrawWord (typedPacketCore C aCode bCode budget t) d)
  change (1 / (((2 : ℕ)^(checkWidth C t + leftWidth C (combinedAlice V t) +
    rightWidth C (combinedBob V t)) : ℕ) : ℝ)) *
      ((NativeCodeMaskDraws.grid (budget,checkWidth C t,
        leftWidth C (combinedAlice V t),rightWidth C (combinedBob V t))).map H).sum = _
  rw [grid_expect_of_masks (checkIndex C t) (leftIndex C (combinedAlice V t))
    (rightIndex C (combinedBob V t)) budget h H, paired_expect]
  apply congrArg (fun v : Bits (IxW C t) → ℝ => 𝔼 j, v j)
  funext w
  rw [paired_expect]
  apply congrArg (fun v : Bits (IxA C (combinedAlice V t)) → ℝ => 𝔼 j, v j)
  funext a
  apply congrArg (fun v : Bits (IxB C (combinedBob V t)) → ℝ => 𝔼 j, v j)
  funext b
  exact congrArg f (typedPacketCore_word C aCode bCode budget t w a b)

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.typedPacketCore_word
#print axioms HaltingLCS.NativeGeneralComparison.typedPacketCore_cost
