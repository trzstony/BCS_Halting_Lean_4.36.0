module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelRobustCore
import Mathlib.Tactic

/-! Exact nearest legal answers in the Fin-indexed view interface.
The actual slot type is preserved by reindexing, including all
coincident read positions. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset CVY CVY.Weighted HaltingLCSCodeView
open HaltingLCSKernelCurveCorrection (Slot relDist relDist_expect legalCurve_iff legalLink_iff
  mem_bounded proofWord proofLink read readLink)
open scoped BigOperators

variable {F B J : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B]
  [Algebra Bit F] {n m p : ℕ}

structure ViewData (F B J : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype B]
    [Algebra Bit F] (n m p : ℕ) where
  nodes : Fin p → F
  points : J → Fin p → Pt F m
  checks : J → Submodule Bit (Fin p → F)
  linkNode : Fin 1 → F
  location : Fin n → Pt F m
  degree : ℕ
  encode : B → F →ₗ[Bit] Bit
  lambda : F →ₗ[Bit] Bit
  coordinate : (q : Line F m) → q.val → F
  positive : ∀ q : Query F J m n, Nonempty (Slots (B := B) nodes linkNode q)

abbrev Name (F B : Type) (n m : ℕ) := Fin n ⊕ (Pt F m × B)

variable (S : ViewData F B J n m p)

def ViewData.views (S : ViewData F B J n m p) :
    Views (Fintype.card (Name F B n m)) (Query F J m n) :=
  asViews S.nodes S.points S.checks S.linkNode S.location S.degree S.encode S.lambda
    S.coordinate S.positive

def ViewData.inputNames (_S : ViewData F B J n m p) :
    Fin n → Fin (Fintype.card (Name F B n m)) :=
  fun a => Fintype.equivFin _ (.inl a)

def typedInput (table : Word (Fintype.card (Name F B n m))) : Fin n → Bit :=
  fun a => table (Fintype.equivFin _ (.inl a))

def typedProof (table : Word (Fintype.card (Name F B n m))) : Pt F m → B → Bit :=
  fun z b => table (Fintype.equivFin _ (.inr (z,b)))

def typedRead (table : Word (Fintype.card (Name F B n m))) (q : Query F J m n) :
    Slots (B := B) S.nodes S.linkNode q → Bit :=
  fun s => table (Fintype.equivFin _ (slotIndex S.nodes S.points S.linkNode S.location q s))

def closestWord (table : Word (Fintype.card (Name F B n m))) (q : Query F J m n) :
    Slots (B := B) S.nodes S.linkNode q → Bit :=
  (nearestView S.views q (HaltingLCSCodeView.restrict S.views q table)).val ∘ Fintype.equivFin _

theorem closestWord_legal (table : Word (Fintype.card (Name F B n m))) (q : Query F J m n) :
    closestWord S table q ∈
      legal S.nodes S.checks S.linkNode S.degree S.encode S.lambda S.coordinate q :=
  (nearestView S.views q (HaltingLCSCodeView.restrict S.views q table)).property

theorem restrict_eq_typedRead (table : Word (Fintype.card (Name F B n m)))
    (q : Query F J m n) (s : Slots (B := B) S.nodes S.linkNode q) :
    HaltingLCSCodeView.restrict S.views q table (Fintype.equivFin _ s) = typedRead S table q s := by
  unfold HaltingLCSCodeView.restrict ViewData.views asViews typedRead
  dsimp only
  rw [Equiv.symm_apply_apply]

theorem closestWord_distance (table : Word (Fintype.card (Name F B n m))) (q : Query F J m n)
    (bit : Bit → Bool) (hinj : Function.Injective bit) :
    relDist (bit ∘ typedRead S table q) (bit ∘ closestWord S table q) =
      viewDistance S.views q (HaltingLCSCodeView.restrict S.views q table) := by
  rw [relDist_expect]
  unfold viewDistance distView
  apply Fintype.expect_equiv (Fintype.equivFin (Slots (B := B) S.nodes S.linkNode q))
  intro s
  change (if bit (typedRead S table q s) ≠ bit (closestWord S table q s) then (1 : ℝ) else 0) =
    mismatch (HaltingLCSCodeView.restrict S.views q table (Fintype.equivFin _ s)) (closestWord S table q s)
  rw [restrict_eq_typedRead]
  by_cases hh : typedRead S table q s = closestWord S table q s
  · simp [mismatch, hh]
  · have hh' : bit (typedRead S table q s) ≠ bit (closestWord S table q s) := hinj.ne hh
    simp [mismatch, hh, hh']

omit [Fintype B] in
theorem lineLegal_iff (d : ℕ) (q : Line F m) (coord : q.val → F)
    (enc : B → F →ₗ[Bit] Bit) (word : q.val × B → Bit) :
    word ∈ lineLegal (d := d) q coord enc ↔
      ∃ P : Polynomial F, P.natDegree ≤ d ∧
        (fun s : q.val × B => enc s.2 (P.eval (coord s.1))) = word := by
  simp only [lineLegal, Submodule.mem_map, mem_bounded]
  rfl

theorem closestLine_exists (table : Word (Fintype.card (Name F B n m))) (q : Line F m) :
    ∃ P : Polynomial F, P.natDegree ≤ S.degree ∧
      (fun (s : q.val × B) => S.encode s.2 (P.eval (S.coordinate q s.1))) =
        closestWord S table (.inl q) := by
  apply (lineLegal_iff S.degree q (S.coordinate q) S.encode _).mp
  exact closestWord_legal S table (.inl q)

theorem closestPartial_exists (table : Word (Fintype.card (Name F B n m)))
    (j : J) (w : Pt F m) :
    ∃ P : Polynomial F, P.natDegree ≤ S.degree * p ∧
      (fun a => P.eval (S.nodes a)) ∈ S.checks j ∧
      (fun s : Slot (B := B) S.nodes => S.encode s.2 (P.eval s.1.val)) =
        closestWord S table (.inr (.inl (j,w))) :=
  (legalCurve_iff S.nodes S.encode (S.degree * p) (S.checks j) _).mp
    (closestWord_legal S table (.inr (.inl (j,w))))

theorem closestLink_exists (table : Word (Fintype.card (Name F B n m)))
    (j : Fin n) (w : Pt F m) :
    ∃ P : Polynomial F, P.natDegree ≤ S.degree ∧
      Sum.elim (fun s : Slot (B := B) S.linkNode => S.encode s.2 (P.eval s.1.val))
        (fun _ : Slot (B := B) S.linkNode => S.lambda (P.eval (S.linkNode 0))) =
        closestWord S table (.inr (.inr (j,w))) :=
  (legalLink_iff S.linkNode S.encode S.lambda (S.linkNode 0) S.degree _).mp
    (closestWord_legal S table (.inr (.inr (j,w))))

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
