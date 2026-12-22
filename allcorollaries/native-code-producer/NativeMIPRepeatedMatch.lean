import NativeMIPBaseMatch
import NativeMIPRepeatedCodec
import NativeMIPVerifierTable
import NativeMIPFairPadding
import NativeMIPFairMerge
import Papers.LowTotalDegree.BCSHalting.UpstreamGame

/-! A seed-consistent matching interface for an executable verifier and
a rectangular nonlocal game. It preserves padding and transports through
the k-fold numeric tuple codec. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3200

namespace HaltingLCS.NativeMIPRepeatedCodec
open NativeMIPVerifierCode NativeMIPFairGame
open QuantumParallelRepetition
open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]


namespace Match
variable {V : Verifier} {w : Input} {G : Game X Y A B}

private theorem qCount_repeat (V : Verifier) (k : ℕ) (w : Input) :
    questionCount (repeatVerifier V k) w = (questionCount V w)^k := by
  unfold questionCount
  exact pow_mul ..

private theorem aCount_repeat (V : Verifier) (k : ℕ) (w : Input) :
    answerCount (repeatVerifier V k) w = (answerCount V w)^k := by
  unfold answerCount
  exact pow_mul ..

private theorem seedCount_repeat (V : Verifier) (k : ℕ) (w : Input) :
    seedCount (repeatVerifier V k) w = (seedCount V w)^k := by
  unfold seedCount
  exact pow_mul ..

def repeatEmb {F : Type} {b : ℕ} (k : ℕ) (e : F ↪ Fin b) :
    (Fin k → F) ↪ Fin (b^k) where
  toFun f := finFunctionFinEquiv (e ∘ f)
  inj' := by
    intro f g h
    have h0 := finFunctionFinEquiv.injective h
    exact funext fun i => e.injective (congrFun h0 i)

theorem repeatEmb_val {F : Type} {b : ℕ} (k : ℕ) (e : F ↪ Fin b) (f : Fin k → F) :
    (repeatEmb k e f).val = pack b k (fun i => (e (f i)).val) := rfl

theorem repeatEmb_digit {F : Type} {b : ℕ} (k : ℕ) (e : F ↪ Fin b) (f : Fin k → F)
    (i : Fin k) : digit b i.val (repeatEmb k e f).val = (e (f i)).val := by
  rw [← unpackFin_val]
  exact congrArg (fun g : Fin k → Fin b => (g i).val)
    (finFunctionFinEquiv.symm_apply_apply (e ∘ f))

def repeatX (M : Match V w G) (k : ℕ) :
    (Fin k → X) ↪ Fin (questionCount (repeatVerifier V k) w) :=
  (repeatEmb k M.ex).trans (finCongr (qCount_repeat V k w).symm).toEmbedding

def repeatY (M : Match V w G) (k : ℕ) :
    (Fin k → Y) ↪ Fin (questionCount (repeatVerifier V k) w) :=
  (repeatEmb k M.ey).trans (finCongr (qCount_repeat V k w).symm).toEmbedding

def repeatA (M : Match V w G) (k : ℕ) :
    (Fin k → A) ↪ Fin (answerCount (repeatVerifier V k) w) :=
  (repeatEmb k M.ea).trans (finCongr (aCount_repeat V k w).symm).toEmbedding

def repeatB (M : Match V w G) (k : ℕ) :
    (Fin k → B) ↪ Fin (answerCount (repeatVerifier V k) w) :=
  (repeatEmb k M.eb).trans (finCongr (aCount_repeat V k w).symm).toEmbedding

private theorem uniformProduct (n k : ℕ) {F : Type} [DecidableEq F]
    (f : Fin n → F) (v : Fin k → F) :
    (∑ r : Fin k → Fin n, if (∀ i, f (r i) = v i) then (1:ℝ) else 0) / (n:ℝ)^k =
      ∏ i : Fin k, (∑ j : Fin n, if f j = v i then (1:ℝ) else 0) / n := by
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun r _ => by
    by_cases h : ∀ i, f (r i) = v i
    · simp [h]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      simp only [show ¬ (∀ j, f (r j) = v j) from fun hn => hi (hn i),ite_false]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem repeat_weight (M : Match V w G) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) :
    (G.repeat k).questionWeight x y =
      (∑ i : Fin (seedCount (repeatVerifier V k) w),
        if (∀ j, M.getX (seedEquiv V k w i j) = x j ∧ M.getY (seedEquiv V k w i j) = y j)
        then (1:ℝ) else 0) / seedCount (repeatVerifier V k) w := by
  let he : Fin (seedCount (repeatVerifier V k) w) ≃ (Fin k → Fin (seedCount V w)) :=
    seedEquiv V k w
  have hsum := Fintype.sum_equiv he
    (fun i => if (∀ j, M.getX (he i j) = x j ∧ M.getY (he i j) = y j) then (1:ℝ) else 0)
    (fun r => if ∀ j, (M.getX (r j), M.getY (r j)) = (x j,y j) then (1:ℝ) else 0)
    (fun _ => by simp only [Prod.mk.injEq])
  calc
    _ = (∑ r : Fin k → Fin (seedCount V w),
        if ∀ j, (M.getX (r j), M.getY (r j)) = (x j,y j) then (1:ℝ) else 0) /
        seedCount (repeatVerifier V k) w := by
      rw [seedCount_repeat,Nat.cast_pow,uniformProduct (seedCount V w) k (fun j => (M.getX j,M.getY j)) (fun j => (x j,y j)),Game.repeat_questionWeight]
      exact Finset.prod_congr rfl fun i _ => by simpa only [Prod.mk.injEq] using M.weight_exact (x i) (y i)
    _ = _ := (congrArg (fun n : ℝ => n / (seedCount (repeatVerifier V k) w : ℝ)) hsum).symm


theorem repeat_accept (M : Match V w G) (k : ℕ)
    (i : Fin (seedCount (repeatVerifier V k) w)) (a : Fin k → A) (b : Fin k → B) :
    (repeatVerifier V k).accept ((w,i.val),(M.repeatA k a).val,(M.repeatB k b).val) =
      (G.repeat k).predicate
        (fun j => M.getX (seedEquiv V k w i j))
        (fun j => M.getY (seedEquiv V k w i j)) a b := by
  apply Bool.eq_iff_iff.mpr
  change accept V k ((w,i.val),(repeatEmb k M.ea a).val,(repeatEmb k M.eb b).val) = true ↔ _
  rw [accept_iff,Game.repeat_predicate_eq_true]
  simp only [acceptAt, ← seedEquiv_val V k w i]
  have hh (j : Fin k) :
      V.accept ((w,(seedEquiv V k w i j).val),
        digit (answerCount V w) j.val (repeatEmb k M.ea a).val,
        digit (answerCount V w) j.val (repeatEmb k M.eb b).val) =
        G.predicate (M.getX (seedEquiv V k w i j)) (M.getY (seedEquiv V k w i j)) (a j) (b j) := by
    rw [repeatEmb_digit,repeatEmb_digit]
    exact M.accept_exact (seedEquiv V k w i j) (a j) (b j)
  exact forall_congr' fun j => Iff.of_eq (congrArg (· = true) (hh j))

theorem repeat_padding (M : Match V w G) (k : ℕ)
    (i : Fin (seedCount (repeatVerifier V k) w))
    (a b : Fin (answerCount (repeatVerifier V k) w))
    (h : (repeatVerifier V k).accept ((w,i.val),a.val,b.val) = true) :
    a ∈ Set.range (M.repeatA k) ∧ b ∈ Set.range (M.repeatB k) := by
  classical
  let a' := Fin.cast (aCount_repeat V k w) a
  let b' := Fin.cast (aCount_repeat V k w) b
  have ha (j : Fin k) : (unpackFin a' j).val = digit (answerCount V w) j.val a.val := rfl
  have hb (j : Fin k) : (unpackFin b' j).val = digit (answerCount V w) j.val b.val := rfl
  change accept V k ((w,i.val),a.val,b.val) = true at h
  have hh (j : Fin k) : unpackFin a' j ∈ Set.range M.ea ∧ unpackFin b' j ∈ Set.range M.eb := by
    apply M.accept_padding (seedEquiv V k w i j)
    rw [ha,hb,seedEquiv_val V k w i j]
    exact (accept_iff V k _).mp h j
  choose f hf using fun j => (hh j).1
  choose g hg using fun j => (hh j).2
  have hfa : M.ea ∘ f = unpackFin a' := funext hf
  have hgb : M.eb ∘ g = unpackFin b' := funext hg
  refine ⟨⟨f,Fin.ext ?_⟩,⟨g,Fin.ext ?_⟩⟩
  · change (finFunctionFinEquiv (M.ea ∘ f)).val = a.val
    rw [hfa]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply a')
  · change (finFunctionFinEquiv (M.eb ∘ g)).val = b.val
    rw [hgb]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply b')

def repeated (M : Match V w G) (k : ℕ) : Match (repeatVerifier V k) w (G.repeat k) where
  ex := M.repeatX k
  ey := M.repeatY k
  ea := M.repeatA k
  eb := M.repeatB k
  getX i j := M.getX (seedEquiv V k w i j)
  getY i j := M.getY (seedEquiv V k w i j)
  alice_exact i := by
    change pack (questionCount V w) k (fun j => V.alice (w,seedAt V (w,i.val) j.val)) =
      (repeatEmb k M.ex (fun j => M.getX (seedEquiv V k w i j))).val
    rw [repeatEmb_val]
    congr 1
    funext j
    rw [← seedEquiv_val V k w i j]
    exact M.alice_exact (seedEquiv V k w i j)
  bob_exact i := by
    change pack (questionCount V w) k (fun j => V.bob (w,seedAt V (w,i.val) j.val)) =
      (repeatEmb k M.ey (fun j => M.getY (seedEquiv V k w i j))).val
    rw [repeatEmb_val]
    congr 1
    funext j
    rw [← seedEquiv_val V k w i j]
    exact M.bob_exact (seedEquiv V k w i j)
  weight_exact x y := by
    rw [M.repeat_weight]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he : (∀ j, M.getX (seedEquiv V k w i j) = x j ∧ M.getY (seedEquiv V k w i j) = y j) ↔
        (fun j : Fin k => M.getX (seedEquiv V k w i j)) = x ∧
          (fun j : Fin k => M.getY (seedEquiv V k w i j)) = y :=
      ⟨fun h => ⟨funext (fun j => (h j).1),funext (fun j => (h j).2)⟩,
        fun h j => ⟨congrFun h.1 j,congrFun h.2 j⟩⟩
    simp only [he]
  accept_exact := M.repeat_accept k
  accept_padding := M.repeat_padding k


end Match
end
end HaltingLCS.NativeMIPRepeatedCodec
#print axioms HaltingLCS.NativeMIPRepeatedCodec.Match.repeat_weight
#print axioms HaltingLCS.NativeMIPRepeatedCodec.Match.repeat_accept

#print axioms HaltingLCS.NativeMIPRepeatedCodec.Match.repeated
