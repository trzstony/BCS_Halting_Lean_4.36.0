import NativeMIPBaseMatch
import NativeMIPFairScoreBridge
import NativeMIPFairBranch
import NativeMIPFairPaddingLaw
import VidickGameValueBridge

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400
namespace HaltingLCS.NativeMIPRepeatedCodec.Match

open NativeMIPVerifierCode NativeMIPFairGame
open QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable {V : Verifier} {w : Input} {G : Game X Y A B}
variable (M : Match V w G)

def xEmb : X ↪ Fin (nQuestion V w) where
  toFun x := ⟨xTag (M.ex x).val, by
    have h := (M.ex x).isLt
    have hq : 0 < questionCount V w := by unfold questionCount; positivity
    change 2*(M.ex x).val < 2*(questionCount V w-1)+1+1
    omega⟩
  inj' x y h := M.ex.injective (Fin.ext (by
    have he := congrArg Fin.val h
    change 2*(M.ex x).val = 2*(M.ex y).val at he
    omega))

def yEmb : Y ↪ Fin (nQuestion V w) where
  toFun y := ⟨yTag (M.ey y).val, by
    have h := (M.ey y).isLt
    have hq : 0 < questionCount V w := by unfold questionCount; positivity
    change 2*(M.ey y).val+1 < 2*(questionCount V w-1)+1+1
    omega⟩
  inj' x y h := M.ey.injective (Fin.ext (by
    have he := congrArg Fin.val h
    change 2*(M.ey x).val+1 = 2*(M.ey y).val+1 at he
    omega))

theorem answerSize : nAnswer V w = answerCount V w := by
  have h : 0 < answerCount V w := by unfold answerCount; positivity
  change answerCount V w - 1 + 1 = answerCount V w
  omega

def aEmb : A ↪ Fin (nAnswer V w) :=
  M.ea.trans (finCongr (answerSize (V := V) (w := w)).symm).toEmbedding

def bEmb : B ↪ Fin (nAnswer V w) :=
  M.eb.trans (finCongr (answerSize (V := V) (w := w)).symm).toEmbedding

abbrev paddedGame := NativeMIPFairPadding.padded G M.xEmb M.yEmb M.aEmb M.bEmb

abbrev paddedVidick := VidickGameValueBridge.convert (M.paddedGame)

theorem mass_merge (x y : Fin (nQuestion V w)) :
    M.paddedVidick.μ x y =
      (∑ i : Fin (seedCount V w), (branchGameData (data V w) (branch V (w,i.val))).game.μ x y) /
      seedCount V w := by
  classical
  let f (i : Fin (seedCount V w)) := (M.getX i,M.getY i)
  have hm (u v) : G.questionWeight u v =
      (∑ i, if f i = (u,v) then (1:ℝ) else 0) /
      Fintype.card (Fin (seedCount V w)) := by
    simpa only [Fintype.card_fin,f,Prod.mk.injEq] using M.weight_exact u v
  change NativeMIPFairPadding.weight G M.xEmb M.yEmb x y = _
  rw [NativeMIPFairPadding.weight_count G M.xEmb M.yEmb f hm,Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [branch_mu _ _ (branch_valid V w i.val i.2)]
  change (if (M.xEmb (M.getX i),M.yEmb (M.getY i)) = (x,y) then (1:ℝ) else 0) =
    (if x.val = xTag (V.alice (w,i.val)) ∧ y.val = yTag (V.bob (w,i.val)) then 1 else 0)
  rw [M.alice_exact,M.bob_exact]
  simp [Prod.mk.injEq,Fin.ext_iff,xEmb,yEmb,eq_comm]; rfl

theorem predicate_merge (i : Fin (seedCount V w))
    (x y : Fin (nQuestion V w)) (a b : Fin (nAnswer V w))
    (hn : 0 < (branchGameData (data V w) (branch V (w,i.val))).game.μ x y) :
    (branchGameData (data V w) (branch V (w,i.val))).game.D x y a b =
      M.paddedVidick.D x y a b := by
  classical
  rw [branch_mu _ _ (branch_valid V w i.val i.2)] at hn
  have hs : x.val = xTag (branch V (w,i.val)).1 ∧
      y.val = yTag (branch V (w,i.val)).2.1 := by
    split at hn
    · assumption
    · exact False.elim ((lt_irrefl (0:ℝ)) hn)
  have hx : x = M.xEmb (M.getX i) := Fin.ext (hs.1.trans (congrArg xTag (M.alice_exact i)))
  have hy : y = M.yEmb (M.getY i) := Fin.ext (hs.2.trans (congrArg yTag (M.bob_exact i)))
  let a' := Fin.cast (answerSize (V := V) (w := w)) a
  let b' := Fin.cast (answerSize (V := V) (w := w)) b
  rw [branch_D _ _ _ _ _ _ hs.1 hs.2,hx,hy]
  change decide ((a.val,b.val) ∈ accepted V (w,i.val)) =
    (M.paddedGame).predicate (M.xEmb (M.getX i)) (M.yEmb (M.getY i)) a b
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have hmem : (a.val,b.val) ∈ accepted V (w,i.val) ↔ V.accept ((w,i.val),a.val,b.val) = true :=
    accepted_mem_iff V (w,i.val) a.val b.val a'.isLt b'.isLt
  rw [hmem]
  constructor
  · intro ha
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := M.accept_padding i a' b' ha
    have ha' : a = M.aEmb u := by
      apply Fin.ext
      exact (congrArg Fin.val hu).symm
    have hb' : b = M.bEmb v := by
      apply Fin.ext
      exact (congrArg Fin.val hv).symm
    rw [ha',hb',NativeMIPFairPadding.padded_image,NativeMIPFairPadding.expanded_image]
    rw [ha',hb'] at ha
    exact (congrArg (· = true) (M.accept_exact i u v)).mp ha
  · intro hp
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := NativeMIPFairPadding.padded_accept G M.xEmb M.yEmb M.aEmb M.bEmb _ _ a b hp
    rw [← hu,← hv,NativeMIPFairPadding.padded_image,NativeMIPFairPadding.expanded_image] at hp
    rw [← hu,← hv]
    exact (M.accept_exact i u v).trans hp

include M in
theorem value_eq : value (data V w) = entangledValue G := by
  calc
    value (data V w) = MIPRE.quantumValue M.paddedVidick := by
      apply value_eq_game V w M.paddedVidick
      · exact M.mass_merge
      · exact M.predicate_merge
    _ = entangledValue M.paddedGame := VidickGameValueBridge.value_eq M.paddedGame
    _ = entangledValue G := NativeMIPFairPadding.value_padded G M.xEmb M.yEmb M.aEmb M.bEmb


end
end HaltingLCS.NativeMIPRepeatedCodec.Match
#print axioms HaltingLCS.NativeMIPRepeatedCodec.Match.value_eq
