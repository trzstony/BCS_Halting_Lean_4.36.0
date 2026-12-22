import NativeGridLiteralWire

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
namespace IndexedData
open Primrec

/-- Disjoint tags on Alice's row indices and Bob's variable labels keep
the upstream same-question constraint off the sampler support. -/
def xTag (x : ℕ) : ℕ := 2*x
def yTag (y : ℕ) : ℕ := 2*y+1
def nX (L : List Row) : ℕ := 2 * max L.length (bound L) + 1

theorem xTag_rec : Primrec xTag := nat_mul.comp (const 2) Primrec.id
theorem yTag_rec : Primrec yTag := succ.comp (nat_mul.comp (const 2) Primrec.id)
theorem nX_rec : Primrec nX := succ.comp (nat_mul.comp (const 2) (nat_max.comp list_length bound_rec))

def rectangle (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range n).map (Prod.mk i)

theorem rectangle_rec : Primrec₂ rectangle :=
  (list_flatMap (list_range.comp fst)
    (list_map (list_range.comp (snd.comp fst))
      (snd.comp fst |>.pair snd).to₂).to₂).to₂

theorem mem_rectangle (m n i j : ℕ) : (i,j) ∈ rectangle m n ↔ i < m ∧ j < n := by
  simp [rectangle, Prod.ext_iff, eq_comm]

theorem rectangle_nodup (m n : ℕ) : (rectangle m n).Nodup := by
  unfold rectangle
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i _
    exact (List.nodup_range).map (Prod.mk_right_injective i)
  · refine List.nodup_range.imp ?_
    intro a b hab
    unfold Function.onFun
    rw [List.disjoint_left]
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.fst he.symm)

def weightList (L : List Row) : List (ℕ × ℕ × ℕ) :=
  (rectangle L.length (bound L)).map fun z =>
    (xTag z.1, yTag z.2, countAt (getRow L z.1) z.2)

theorem weightList_rec : Primrec weightList :=
  list_map (rectangle_rec.comp list_length bound_rec)
    (((xTag_rec.comp (fst.comp snd)).pair ((yTag_rec.comp (snd.comp snd)).pair
      (countAt_rec.comp (getRow_rec.comp fst (fst.comp snd)) (snd.comp snd)))).to₂)

def acceptList (L : List Row) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rectangle L.length (bound L)).flatMap fun z =>
    (rectangle 8 2).filterMap fun ab =>
      bif payoff (L,0,0) (z.1,z.2,ab.1,ab.2) then
        some (xTag z.1, yTag z.2, ab.1, ab.2) else none

theorem acceptList_rec : Primrec acceptList := by
  let U := (List Row × ℕ × ℕ) × ℕ × ℕ
  have L : Primrec (fun u : U => u.1.1) := fst.comp fst
  have x : Primrec (fun u : U => u.1.2.1) := fst.comp (snd.comp fst)
  have y : Primrec (fun u : U => u.1.2.2) := snd.comp (snd.comp fst)
  have a : Primrec (fun u : U => u.2.1) := fst.comp snd
  have b : Primrec (fun u : U => u.2.2) := snd.comp snd
  have opt : Primrec fun u : U =>
      bif payoff (u.1.1,0,0) (u.1.2.1,u.1.2.2,u.2.1,u.2.2) then
        some (xTag u.1.2.1,yTag u.1.2.2,u.2.1,u.2.2) else none :=
    Primrec.cond (payoff_rec.comp (L.pair (const (0,0))) (x.pair (y.pair (a.pair b))))
      (option_some_iff.mpr ((xTag_rec.comp x).pair ((yTag_rec.comp y).pair (a.pair b))))
      (const none)
  exact list_flatMap (rectangle_rec.comp list_length bound_rec)
    ((listFilterMap (const (rectangle 8 2)) opt.to₂).to₂)

theorem xTag_injective : Function.Injective xTag := by intro x y h; unfold xTag at h; omega
theorem yTag_injective : Function.Injective yTag := by intro x y h; unfold yTag at h; omega
theorem xTag_ne_yTag (x y : ℕ) : xTag x ≠ yTag y := by unfold xTag yTag; omega

theorem acc_mem (L : List Row) (x y a b : ℕ) :
    (x,y,a,b) ∈ acceptList L ↔
      ∃ i < L.length, ∃ j < bound L,
        x = xTag i ∧ y = yTag j ∧ a < 8 ∧ b < 2 ∧ payoff (L,0,0) (i,j,a,b) = true := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hij,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,v⟩,huv,h⟩ := List.mem_filterMap.mp h
    by_cases hp : payoff (L,0,0) (i,j,u,v) = true
    · simp [hp] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      have hi := (mem_rectangle _ _ _ _).mp hij
      have hav := (mem_rectangle _ _ _ _).mp huv
      exact ⟨i,hi.1,j,hi.2,rfl,rfl,hav.1,hav.2,hp⟩
    · simp [hp] at h
  · rintro ⟨i,hi,j,hj,rfl,rfl,ha,hb,hp⟩
    exact List.mem_flatMap.mpr ⟨(i,j),(mem_rectangle _ _ _ _).mpr ⟨hi,hj⟩,
      List.mem_filterMap.mpr ⟨(a,b),(mem_rectangle _ _ _ _).mpr ⟨ha,hb⟩,by simp [hp]⟩⟩

end IndexedData
end HaltingLCS.NativeGridFeasibility.LiteralWire
