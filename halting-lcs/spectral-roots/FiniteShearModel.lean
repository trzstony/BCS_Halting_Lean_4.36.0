import RootShearCutoffs
import FiniteColumnSpectrum
import LinearShearDegrees
import Mathlib.Tactic

/-! In each finite cylinder, a shear is calculated in the smallest
ambient space needed to compare both level events. Changing the cap
does not impose any invariance assumption on the ring. -/

noncomputable section

set_option linter.unusedSectionVars false

namespace HaltingLCS.SpectralRoots.FiniteShearModel

open WordCutoff RootShearCutoffs LinearShearDegrees FiniteColumnSpectrum
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection

variable {A : Type} [Ring A] [Algebra (ZMod 2) A]
variable (p q : Submodule (ZMod 2) A)

def extension (l : Dual p) : Character A := l.exists_extend.choose

theorem extension_apply (l : Dual p) (x : p) : extension p l x.val = l x :=
  DFunLike.congr_fun l.exists_extend.choose_spec x

def pairExtension (l : Dual (p × q)) : Character A × Character A :=
  (extension p (l.comp (LinearMap.inl (ZMod 2) p q)),
    extension q (l.comp (LinearMap.inr (ZMod 2) p q)))

theorem fst_pairExtension (l : Dual (p × q)) (x : p) :
    (pairExtension p q l).1 x.val = l (x,0) :=
  extension_apply p _ x

theorem snd_pairExtension (l : Dual (p × q)) (x : q) :
    (pairExtension p q l).2 x.val = l (0,x) :=
  extension_apply q _ x

variable (D : Submodule (ZMod 2) A) (n : ℕ)

abbrev Small := level D n
abbrev Large := level D (n+1)
abbrev Mid := Large D n × Small D n

def mixed (o : Bool) (b : Mid D n) : A × A :=
  if o then (b.2.val,b.1.val) else (b.1.val,b.2.val)

def mixedLin (o : Bool) : Mid D n →ₗ[ZMod 2] A × A :=
  if o then ((Small D n).subtype.prodMap (Large D n).subtype).comp
      (LinearEquiv.prodComm (ZMod 2) (Large D n) (Small D n)).toLinearMap
  else (Large D n).subtype.prodMap (Small D n).subtype

theorem mixedLin_apply (o : Bool) (b : Mid D n) :
    mixedLin D n o b = mixed D n o b := by cases o <;> rfl

def midIntoLarge (o : Bool) : Mid D n →ₗ[ZMod 2] Large D n × Large D n :=
  if o then ((inclusion D (Nat.le_succ n)).prodMap LinearMap.id).comp
      (LinearEquiv.prodComm (ZMod 2) (Large D n) (Small D n)).toLinearMap
  else LinearMap.id.prodMap (inclusion D (Nat.le_succ n))

theorem midIntoLarge_apply (o : Bool) (b : Mid D n) :
    midIntoLarge D n o b =
      if o then (inclusion D (Nat.le_succ n) b.2,b.1)
      else (b.1,inclusion D (Nat.le_succ n) b.2) := by cases o <;> rfl

def smallIntoMid (o : Bool) : Small D n × Small D n →ₗ[ZMod 2] Mid D n :=
  if o then ((inclusion D (Nat.le_succ n)).prodMap LinearMap.id).comp
      (LinearEquiv.prodComm (ZMod 2) (Small D n) (Small D n)).toLinearMap
  else (inclusion D (Nat.le_succ n)).prodMap LinearMap.id

def shearLin (a : D) : Mid D n →ₗ[ZMod 2] Mid D n :=
  ((LinearMap.fst (ZMod 2) (Large D n) (Small D n)) +
    (WordCutoff.mulLeft D a n).comp (LinearMap.snd (ZMod 2) (Large D n) (Small D n))).prod
    (LinearMap.snd (ZMod 2) (Large D n) (Small D n))

theorem shearLin_apply (a : D) (b : Mid D n) :
    shearLin D n a b = (b.1 + WordCutoff.mulLeft D a n b.2,b.2) := rfl

variable [CharP A 2]

theorem shearLin_involutive (a : D) : Function.Involutive (shearLin D n a) := by
  intro b
  rw [shearLin_apply,shearLin_apply]
  apply Prod.ext
  · apply Subtype.ext
    change b.1.val + a.val*b.2.val + a.val*b.2.val = b.1.val
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · rfl

def shearEquiv (a : D) : Mid D n ≃ₗ[ZMod 2] Mid D n :=
  { shearLin D n a with
    invFun := shearLin D n a
    left_inv := shearLin_involutive D n a
    right_inv := shearLin_involutive D n a }

theorem shearEquiv_apply (a : D) (b : Mid D n) :
    shearEquiv D n a b = (b.1 + WordCutoff.mulLeft D a n b.2,b.2) := rfl

theorem shear_model (o : Bool) (a : D) (b : Mid D n) :
    mixedLin D n o (shearEquiv D n a b) = shearParam o a.val (mixedLin D n o b) := by
  cases o <;> rfl

def orientPair (o : Bool) (l : Dual (Mid D n)) : Character A × Character A :=
  if o then (pairExtension (Large D n) (Small D n) l).swap
  else pairExtension (Large D n) (Small D n) l

theorem fst_orientPair (l : Dual (Mid D n)) (x : Small D n) :
    ∀ o, (orientPair D n o l).1 x.val = l (smallIntoMid D n o (x,0)) := by
  intro o
  cases o
  · exact fst_pairExtension _ _ l (inclusion D (Nat.le_succ n) x)
  · exact snd_pairExtension _ _ l x

theorem snd_orientPair (l : Dual (Mid D n)) (x : Small D n) :
    ∀ o, (orientPair D n o l).2 x.val = l (smallIntoMid D n o (0,x)) := by
  intro o
  cases o
  · exact snd_pairExtension _ _ l x
  · exact fst_pairExtension _ _ l (inclusion D (Nat.le_succ n) x)

theorem orientPair_after_shear (o : Bool) (a : D) (l : Dual (Mid D n)) (x : Small D n) :
    (orientPair D n o (l.comp (shearLin D n a))).1 x.val =
      (orientedShear o a.val (orientPair D n o l)).1 x.val ∧
    (orientPair D n o (l.comp (shearLin D n a))).2 x.val =
      (orientedShear o a.val (orientPair D n o l)).2 x.val := by
  cases o
  · constructor
    · rw [fst_orientPair]
      change l (inclusion D (Nat.le_succ n) x + WordCutoff.mulLeft D a n 0,0) = _
      rw [map_zero,add_zero]
      exact (fst_orientPair D n l x false).symm
    · rw [snd_orientPair]
      change l (0 + WordCutoff.mulLeft D a n x,x) =
        (pairExtension _ _ l).2 x.val + (pairExtension _ _ l).1 (a.val*x.val)
      change l (0 + WordCutoff.mulLeft D a n x,x) =
        (pairExtension _ _ l).2 x.val + (pairExtension _ _ l).1 (WordCutoff.mulLeft D a n x).val
      rw [zero_add,snd_pairExtension,fst_pairExtension]
      rw [← map_add]
      congr 1; simp
  · constructor
    · rw [fst_orientPair]
      change l (0 + WordCutoff.mulLeft D a n x,x) =
        (pairExtension _ _ l).2 x.val + (pairExtension _ _ l).1 (a.val*x.val)
      change l (0 + WordCutoff.mulLeft D a n x,x) =
        (pairExtension _ _ l).2 x.val + (pairExtension _ _ l).1 (WordCutoff.mulLeft D a n x).val
      rw [zero_add,snd_pairExtension,fst_pairExtension]
      rw [← map_add]
      congr 1; simp
    · rw [snd_orientPair]
      change l (inclusion D (Nat.le_succ n) x + WordCutoff.mulLeft D a n 0,0) = _
      rw [map_zero,add_zero]
      exact (snd_orientPair D n l x true).symm

abbrev fullPair (l : Dual (Large D n × Large D n)) : Character A × Character A :=
  pairExtension (Large D n) (Large D n) l

theorem full_mid_fst (o : Bool) (l : Dual (Large D n × Large D n)) (x : Small D n) :
    (orientPair D n o (l.comp (midIntoLarge D n o))).1 x.val = (fullPair D n l).1 x.val := by
  rw [fst_orientPair]
  change _ = (fullPair D n l).1 (inclusion D (Nat.le_succ n) x).val
  rw [fst_pairExtension]
  cases o <;> rfl

theorem full_mid_snd (o : Bool) (l : Dual (Large D n × Large D n)) (x : Small D n) :
    (orientPair D n o (l.comp (midIntoLarge D n o))).2 x.val = (fullPair D n l).2 x.val := by
  rw [snd_orientPair]
  change _ = (fullPair D n l).2 (inclusion D (Nat.le_succ n) x).val
  rw [snd_pairExtension]
  cases o <;> rfl

theorem full_mid_first_source (l : Dual (Large D n × Large D n)) (x : Large D n) :
    (orientPair D n false (l.comp (midIntoLarge D n false))).1 x.val = (fullPair D n l).1 x.val := by
  change (pairExtension _ _ (l.comp (midIntoLarge D n false))).1 x.val = _
  rw [fst_pairExtension, fst_pairExtension]
  rfl

theorem full_mid_second_source (l : Dual (Large D n × Large D n)) (x : Large D n) :
    (orientPair D n true (l.comp (midIntoLarge D n true))).2 x.val = (fullPair D n l).2 x.val := by
  change (pairExtension _ _ (l.comp (midIntoLarge D n true))).1 x.val = _
  rw [fst_pairExtension, snd_pairExtension]
  rfl

theorem full_mid_after_shear (o : Bool) (a : D) (l : Dual (Large D n × Large D n))
    (x : Small D n) :
    (orientedShear o a.val (orientPair D n o (l.comp (midIntoLarge D n o)))).1 x.val =
       (orientedShear o a.val (fullPair D n l)).1 x.val ∧
    (orientedShear o a.val (orientPair D n o (l.comp (midIntoLarge D n o)))).2 x.val =
       (orientedShear o a.val (fullPair D n l)).2 x.val := by
  cases o
  · refine ⟨full_mid_fst D n false l x,?_⟩
    change (orientPair D n false (l.comp (midIntoLarge D n false))).2 x.val +
        (orientPair D n false (l.comp (midIntoLarge D n false))).1 (a.val*x.val) =
        (fullPair D n l).2 x.val + (fullPair D n l).1 (a.val*x.val)
    rw [full_mid_snd]
    exact congrArg (_ + ·) (full_mid_first_source D n l (WordCutoff.mulLeft D a n x))
  · refine ⟨?_,full_mid_snd D n true l x⟩
    change (orientPair D n true (l.comp (midIntoLarge D n true))).1 x.val +
        (orientPair D n true (l.comp (midIntoLarge D n true))).2 (a.val*x.val) =
        (fullPair D n l).1 x.val + (fullPair D n l).2 (a.val*x.val)
    rw [full_mid_fst]
    exact congrArg (_ + ·) (full_mid_second_source D n l (WordCutoff.mulLeft D a n x))

theorem orientationScore_via_mid (o : Bool) (a : D) (l : Dual (Large D n × Large D n)) :
    orientationScore D n o a.val (orientPair D n o (l.comp (midIntoLarge D n o))) =
      orientationScore D n o a.val (fullPair D n l) := by
  unfold orientationScore
  rw [pairLevel_congr D
      (fun w hw => full_mid_fst D n o l ⟨wordValue w, word_mem_level D w hw⟩)
      (fun w hw => full_mid_snd D n o l ⟨wordValue w, word_mem_level D w hw⟩)]
  rw [pairLevel_congr D
      (fun w hw => (full_mid_after_shear D n o a l ⟨wordValue w, word_mem_level D w hw⟩).1)
      (fun w hw => (full_mid_after_shear D n o a l ⟨wordValue w, word_mem_level D w hw⟩).2)]

theorem orientationScore_anti (o : Bool) (a : D) (l : Dual (Mid D n)) :
    orientationScore D n o a.val (orientPair D n o (l.comp (shearLin D n a))) =
      -orientationScore D n o a.val (orientPair D n o l) := by
  let P := orientPair D n o l
  let Q := orientPair D n o (l.comp (shearLin D n a))
  have hQP (w : List D) (hw : w.length ≤ n) :=
    orientPair_after_shear D n o a l ⟨wordValue w, word_mem_level D w hw⟩
  have hPQ (w : List D) (hw : w.length ≤ n) : 
      P.1 (wordValue w) = (orientedShear o a.val Q).1 (wordValue w) ∧
      P.2 (wordValue w) = (orientedShear o a.val Q).2 (wordValue w) := by
    have he : (l.comp (shearLin D n a)).comp (shearLin D n a) = l := by
      apply LinearMap.ext
      intro x
      exact congrArg l (shearLin_involutive D n a x)
    have hh := orientPair_after_shear D n o a (l.comp (shearLin D n a))
      ⟨wordValue w, word_mem_level D w hw⟩
    rwa [he] at hh
  have h₁ : pairLevel D n Q = pairLevel D n (orientedShear o a.val P) :=
    pairLevel_congr D (fun w hw => (hQP w hw).1) fun w hw => (hQP w hw).2
  have h₂ : pairLevel D n P = pairLevel D n (orientedShear o a.val Q) :=
    pairLevel_congr D (fun w hw => (hPQ w hw).1) fun w hw => (hPQ w hw).2
  change score (pairLevel D n Q) (pairLevel D n (orientedShear o a.val Q)) =
      -score (pairLevel D n P) (pairLevel D n (orientedShear o a.val P))
  rw [h₁, ← h₂, score_swap]

theorem tied_via_mid (o : Bool) (l : Dual (Large D n × Large D n)) :
    tied D n (orientPair D n o (l.comp (midIntoLarge D n o))) ↔
    tied D n (fullPair D n l) :=
  tied_congr D
    (fun w hw => full_mid_fst D n o l ⟨wordValue w, word_mem_level D w hw⟩)
    (fun w hw => full_mid_snd D n o l ⟨wordValue w, word_mem_level D w hw⟩)

theorem tied_via_mid_after (o : Bool) (a : D) (l : Dual (Large D n × Large D n)) :
    tied D n (orientPair D n o ((l.comp (midIntoLarge D n o)).comp (shearLin D n a))) ↔
    tied D n (orientedShear o a.val (fullPair D n l)) := by
  have hh (w : List D) (hw : w.length ≤ n) :=
    orientPair_after_shear D n o a (l.comp (midIntoLarge D n o))
      ⟨wordValue w, word_mem_level D w hw⟩
  have he (w : List D) (hw : w.length ≤ n) :=
    full_mid_after_shear D n o a l ⟨wordValue w, word_mem_level D w hw⟩
  exact tied_congr D (fun w hw => (hh w hw).1.trans (he w hw).1)
    (fun w hw => (hh w hw).2.trans (he w hw).2)

end HaltingLCS.SpectralRoots.FiniteShearModel
