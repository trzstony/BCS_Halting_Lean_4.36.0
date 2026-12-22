import NativeCodeWeightedJoin

/-! Joining weighted occurrence lists preserves positivity and a
word-level coverage condition. The root scaling uses the actual number
of input root packets. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeCodeWeightedJoin

variable {A : Type}

def GoodRows (P : Word A → Prop) (rs : Rows A) : Prop :=
  ∀ z ∈ rs, 0 < value z ∧ P z.1

theorem GoodRows.append {P : Word A → Prop} {a b : Rows A}
    (ha : GoodRows P a) (hb : GoodRows P b) : GoodRows P (a ++ b) := by
  intro z hz
  rcases List.mem_append.mp hz with ha' | hb'
  · exact ha z ha'
  · exact hb z hb'

theorem GoodRows.scale (P : Word A → Prop) (k : ℕ) (hk : 0 < k)
    (a : Rows A) (h : GoodRows P a) : GoodRows P (scaleRows (k,a)) := by
  intro z hz
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp hz
  have h' := h a' ha'
  rw [scaleRow_payload,scaleRow_exact]
  exact ⟨div_pos h'.1 (by exact_mod_cast hk),h'.2⟩

theorem GoodRows.scaleRootBlocks (P : Word A → Prop) (k : ℕ) (hk : 0 < k)
    (qs : List (RootLaws A)) (h : ∀ q ∈ qs, GoodRows P q.1 ∧ GoodRows P q.2) :
    GoodRows P (rootRows (k,qs)) := by
  induction qs with
  | nil => intro z hz; cases hz
  | cons q qs ih =>
    change GoodRows P ((scaleRows (k,q.1) ++ scaleRows (k,q.2)) ++ rootRows (k,qs))
    have hq := h q (List.mem_cons_self ..)
    exact ((GoodRows.scale P k hk q.1 hq.1).append (GoodRows.scale P k hk q.2 hq.2)).append
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem GoodRows.assemble (P : Word A → Prop) (p : Input A)
    (hne : 0 < p.2.1.length) (hLit : GoodRows P p.1)
    (hC : ∀ q ∈ p.2.1, GoodRows P q.1 ∧ GoodRows P q.2) :
    GoodRows P (assemble p).1 := by
  unfold HaltingLCS.NativeCodeWeightedJoin.assemble
  exact (GoodRows.scale P _ (by decide) _ hLit).append
    (GoodRows.scaleRootBlocks P _ (by omega) _ hC)

end HaltingLCS.NativeCodeWeightedJoin

#print axioms HaltingLCS.NativeCodeWeightedJoin.GoodRows.assemble
