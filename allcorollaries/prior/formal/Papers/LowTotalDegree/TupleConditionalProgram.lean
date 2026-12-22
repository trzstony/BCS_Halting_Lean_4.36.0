module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The fresh-block decision-tree model used by the answer-reduction sampler.
The type records the exact number of stages; the partition invariant holds on
every branch, including stages with zero output and branches that cannot occur. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

abbrev BinaryWord (S : Type) := S → ZMod 2

/-- A stage reads a finite block and returns a linear vector of bits. The
continuation (including its block and map) depends only on that readout.
A leaf packages the accumulated readouts into the external question type. -/
inductive ConditionalProgram (S X : Type) : ℕ → Type 1 where
  | done (x : X) : ConditionalProgram S X 0
  | step {n : ℕ} (B : Finset S) (O : Type) (hO : Finite O)
      (read : BinaryWord B →ₗ[ZMod 2] BinaryWord O)
      (next : BinaryWord O → ConditionalProgram S X n) :
      ConditionalProgram S X (n + 1)

namespace ConditionalProgram

variable {S T P Q X Y Z : Type} {n : ℕ}

/-- Restriction or reindexing of bit coordinates is linear. -/
def pull (f : P → Q) : BinaryWord Q →ₗ[ZMod 2] BinaryWord P where
  toFun u := u ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply (f : P → Q) (u : BinaryWord Q) (p : P) : pull f u p = u (f p) := rfl

def run : {n : ℕ} → ConditionalProgram S X n → BinaryWord S → X
  | 0, .done x, _ => x
  | _ + 1, .step B _ _ read next, seed => run (next (read (fun b : B => seed b.1))) seed

/-- For every path, each available register is used exactly once and
no register outside the available set is used. -/
def Consumes [DecidableEq S] : {n : ℕ} → ConditionalProgram S X n → Finset S → Prop
  | 0, .done _, rem => rem = ∅
  | _ + 1, .step B _ _ _ next, rem => B ⊆ rem ∧ ∀ o, Consumes (next o) (rem \ B)

/-- Terminal question packaging cannot add any stage or read any seed bit. -/
def map (f : X → Y) : {n : ℕ} → ConditionalProgram S X n → ConditionalProgram S Y n
  | 0, .done x => .done (f x)
  | _ + 1, .step B O hO read next => .step B O hO read (fun o => map f (next o))

@[simp] theorem run_map (f : X → Y) (p : ConditionalProgram S X n) (u : BinaryWord S) :
    (p.map f).run u = f (p.run u) := by
  induction p with
  | done => rfl
  | step B O hO read next ih => exact ih _

theorem consumes_map [DecidableEq S] (f : X → Y) (p : ConditionalProgram S X n) (rem : Finset S)
    (hp : p.Consumes rem) : (p.map f).Consumes rem := by
  induction p generalizing rem with
  | done => exact hp
  | step B O hO read next ih =>
    exact ⟨hp.1, fun o => ih o _ (hp.2 o)⟩

/-- Add one empty stage at the end of each branch. -/
def appendEmpty : {n : ℕ} → ConditionalProgram S X n → ConditionalProgram S X (n + 1)
  | 0, .done x => .step ∅ PEmpty inferInstance 0 (fun _ => .done x)
  | _ + 1, .step B O hO read next => .step B O hO read (fun o => appendEmpty (next o))

@[simp] theorem run_appendEmpty (p : ConditionalProgram S X n) (u : BinaryWord S) :
    p.appendEmpty.run u = p.run u := by
  induction p with
  | done => rfl
  | step B O hO read next ih => exact ih _

theorem consumes_appendEmpty [DecidableEq S] (p : ConditionalProgram S X n) (rem : Finset S)
    (hp : p.Consumes rem) : p.appendEmpty.Consumes rem := by
  induction p generalizing rem with
  | done =>
    change rem = ∅ at hp
    subst rem
    constructor
    · exact Finset.empty_subset _
    · intro o
      change (∅ : Finset S) \ ∅ = ∅
      simp
  | step B O hO read next ih => exact ⟨hp.1, fun o => ih o _ (hp.2 o)⟩

/-- Empty stages pad any shorter branch to the stated depth. -/
def pad (p : ConditionalProgram S X n) : (extra : ℕ) → ConditionalProgram S X (n + extra)
  | 0 => p
  | j + 1 => (p.pad j).appendEmpty

@[simp] theorem run_pad (p : ConditionalProgram S X n) (extra : ℕ) (u : BinaryWord S) :
    (p.pad extra).run u = p.run u := by
  induction extra with
  | zero => rfl
  | succ j ih => simp only [pad, run_appendEmpty, ih]

theorem consumes_pad [DecidableEq S] (p : ConditionalProgram S X n) (extra : ℕ) (rem : Finset S)
    (hp : p.Consumes rem) : (p.pad extra).Consumes rem := by
  induction extra with
  | zero => exact hp
  | succ j ih => exact consumes_appendEmpty (p.pad j) rem ih

def padTo (p : ConditionalProgram S X n) (m : ℕ) (hm : n ≤ m) : ConditionalProgram S X m :=
  cast (congrArg (ConditionalProgram S X) (Nat.add_sub_of_le hm)) (p.pad (m - n))

private theorem run_cast {a b : ℕ} (he : a = b) (p : ConditionalProgram S X a) (u : BinaryWord S) :
    (cast (congrArg (ConditionalProgram S X) he) p).run u = p.run u := by subst b; rfl

@[simp] theorem run_padTo (p : ConditionalProgram S X n) (m : ℕ) (hm : n ≤ m) (u : BinaryWord S) :
    (p.padTo m hm).run u = p.run u := by
  exact (run_cast (Nat.add_sub_of_le hm) (p.pad (m - n)) u).trans (run_pad p (m - n) u)

private theorem consumes_cast [DecidableEq S] {a b : ℕ} (he : a = b)
    (p : ConditionalProgram S X a) (rem : Finset S) :
    (cast (congrArg (ConditionalProgram S X) he) p).Consumes rem ↔ p.Consumes rem := by subst b; rfl

theorem consumes_padTo [DecidableEq S] (p : ConditionalProgram S X n) (m : ℕ) (hm : n ≤ m)
    (rem : Finset S) (hp : p.Consumes rem) : (p.padTo m hm).Consumes rem := by
  exact (consumes_cast (Nat.add_sub_of_le hm) (p.pad (m - n)) rem).mpr
    (consumes_pad p _ rem hp)

def blockEmbed (e : S ↪ T) (B : Finset S) : B → (B.map e) :=
  fun b => ⟨e b.1, mem_map_of_mem e b.2⟩

/-- A program over one register can be run on its embedding into a larger
disjoint union, retaining exactly its consumed blocks. -/
def embed (e : S ↪ T) : {n : ℕ} → ConditionalProgram S X n → ConditionalProgram T X n
  | 0, .done x => .done x
  | _ + 1, .step B O hO read next =>
    .step (B.map e) O hO (read.comp (pull (blockEmbed e B))) (fun o => embed e (next o))

@[simp] theorem run_embed (e : S ↪ T) (p : ConditionalProgram S X n) (u : BinaryWord T) :
    (p.embed e).run u = p.run (u ∘ e) := by
  induction p with
  | done => rfl
  | step B O hO read next ih => exact ih _

theorem consumes_embed [DecidableEq S] [DecidableEq T] (e : S ↪ T)
    (p : ConditionalProgram S X n) (rem : Finset S) (hp : p.Consumes rem) :
    (p.embed e).Consumes (rem.map e) := by
  induction p generalizing rem with
  | done =>
    change rem = ∅ at hp
    subst rem
    rfl
  | step B O hO read next ih =>
    refine ⟨Finset.map_subset_map.mpr hp.1, fun o => ?_⟩
    rw [← Finset.map_sdiff]
    exact ih o _ (hp.2 o)

variable [DecidableEq S] [DecidableEq T]

/-- The two independent register masks used when combining schedules. -/
def joinedMask (B : Finset S) (C : Finset T) : Finset (S ⊕ T) :=
  B.map Function.Embedding.inl ∪ C.map Function.Embedding.inr

@[simp] theorem inl_mem_joinedMask {B : Finset S} {C : Finset T} (x : S) :
    Sum.inl x ∈ joinedMask B C ↔ x ∈ B := by
  rw [joinedMask, mem_union, mem_map, mem_map]
  change (((∃ a ∈ B, Sum.inl a = Sum.inl x) ∨
    ∃ b ∈ C, Sum.inr b = Sum.inl x) ↔ x ∈ B)
  simp

@[simp] theorem inr_mem_joinedMask {B : Finset S} {C : Finset T} (x : T) :
    Sum.inr x ∈ joinedMask B C ↔ x ∈ C := by
  rw [joinedMask, mem_union, mem_map, mem_map]
  change (((∃ a ∈ B, Sum.inl a = Sum.inr x) ∨
    ∃ b ∈ C, Sum.inr b = Sum.inr x) ↔ x ∈ C)
  simp

theorem joinedMask_subset {B₁ B₂ : Finset S} {C₁ C₂ : Finset T}
    (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) : joinedMask B₁ C₁ ⊆ joinedMask B₂ C₂ := by
  intro x hx
  cases x with
  | inl x => simpa only [inl_mem_joinedMask] using hB ((inl_mem_joinedMask x).mp hx)
  | inr x => simpa only [inr_mem_joinedMask] using hC ((inr_mem_joinedMask x).mp hx)

theorem joinedMask_sdiff (B₁ B₂ : Finset S) (C₁ C₂ : Finset T) :
    joinedMask B₁ C₁ \ joinedMask B₂ C₂ = joinedMask (B₁ \ B₂) (C₁ \ C₂) := by
  ext x
  cases x <;> simp [mem_sdiff]

def joinedLeft (B : Finset S) (C : Finset T) : B → joinedMask B C :=
  fun b => ⟨Sum.inl b.1, (inl_mem_joinedMask b.1).mpr b.2⟩

def joinedRight (B : Finset S) (C : Finset T) : C → joinedMask B C :=
  fun c => ⟨Sum.inr c.1, (inr_mem_joinedMask c.1).mpr c.2⟩

def joinLinear
    (f : BinaryWord P →ₗ[ZMod 2] BinaryWord S) (g : BinaryWord P →ₗ[ZMod 2] BinaryWord T) :
    BinaryWord P →ₗ[ZMod 2] BinaryWord (S ⊕ T) where
  toFun u := Sum.elim (f u) (g u)
  map_add' u v := by
    funext i
    cases i <;> simp
  map_smul' z u := by
    funext i
    cases i <;> simp

/-- Combine matching stages on disjoint registers; concatenate their bit
outputs by a disjoint-sum index. Neither continuation sees the other
program's bits. -/
def parallel : {n : ℕ} → ConditionalProgram S X n → ConditionalProgram T Y n →
    ConditionalProgram (S ⊕ T) (X × Y) n
  | 0, .done x, .done y => .done (x, y)
  | _ + 1, .step B O hO read₁ next₁, .step C V hV read₂ next₂ =>
    .step (joinedMask B C) (O ⊕ V) (by let _ := hO; let _ := hV; infer_instance)
      (joinLinear (read₁.comp (pull (joinedLeft B C))) (read₂.comp (pull (joinedRight B C))))
      (fun o => parallel (next₁ (o ∘ Sum.inl)) (next₂ (o ∘ Sum.inr)))

@[simp] theorem run_parallel (p : ConditionalProgram S X n) (q : ConditionalProgram T Y n)
    (u : BinaryWord (S ⊕ T)) :
    (p.parallel q).run u = (p.run (u ∘ Sum.inl), q.run (u ∘ Sum.inr)) := by
  induction p with
  | done x => cases q; rfl
  | step B O hO read₁ next₁ ih =>
    cases q with
    | step C V hV read₂ next₂ =>
      exact ih _ _

theorem consumes_parallel (p : ConditionalProgram S X n) (q : ConditionalProgram T Y n)
    (a : Finset S) (b : Finset T) (hp : p.Consumes a) (hq : q.Consumes b) :
    (p.parallel q).Consumes (joinedMask a b) := by
  induction p generalizing a b with
  | done x =>
    cases q with
    | done y =>
      change a = ∅ at hp
      change b = ∅ at hq
      subst a
      subst b
      change joinedMask (∅ : Finset S) (∅ : Finset T) = ∅
      simp [joinedMask]
  | step B O hO read₁ next₁ ih =>
    cases q with
    | step C V hV read₂ next₂ =>
      refine ⟨joinedMask_subset hp.1 hq.1, fun o => ?_⟩
      rw [joinedMask_sdiff]
      exact ih _ _ _ _ (hp.2 _) (hq.2 _)

@[simp] theorem joinedMask_univ [Fintype S] [Fintype T] :
    joinedMask (univ : Finset S) (univ : Finset T) = univ := by
  ext x
  cases x <;> simp

/-- One bit-linear stage on all the registers, including any columns mapped
to zero, followed by terminal question packaging. -/
def one [Fintype S] (O : Type) (hO : Finite O) (read : BinaryWord S →ₗ[ZMod 2] BinaryWord O)
    (pack : BinaryWord O → X) : ConditionalProgram S X 1 :=
  .step univ O hO (read.comp (pull (fun x : S => (⟨x, mem_univ _⟩ : (univ : Finset S)))))
    (fun x => .done (pack x))

omit [DecidableEq S] in
@[simp] theorem run_one [Fintype S] (O : Type) (hO : Finite O)
    (read : BinaryWord S →ₗ[ZMod 2] BinaryWord O) (pack : BinaryWord O → X) (u : BinaryWord S) :
    (one O hO read pack).run u = pack (read u) := rfl

theorem consumes_one [Fintype S] (O : Type) (hO : Finite O)
    (read : BinaryWord S →ₗ[ZMod 2] BinaryWord O) (pack : BinaryWord O → X) :
    (one O hO read pack).Consumes univ := by
  exact ⟨subset_rfl, fun _ => sdiff_self⟩

/-- An initial stage on the first register, choosing a program on the
second register. It covers tag observation and tag erasure. -/
def tagged [Fintype S] (O : Type) (hO : Finite O)
    (read : BinaryWord S →ₗ[ZMod 2] BinaryWord O)
    (next : BinaryWord O → ConditionalProgram T X n) : ConditionalProgram (S ⊕ T) X (n + 1) :=
  .step ((univ : Finset S).map Function.Embedding.inl) O hO
    (read.comp (pull (fun x : S =>
      ⟨Sum.inl x, mem_map_of_mem Function.Embedding.inl (mem_univ x)⟩)))
    (fun o => (next o).embed Function.Embedding.inr)

omit [DecidableEq S] [DecidableEq T] in
@[simp] theorem run_tagged [Fintype S] (O : Type) (hO : Finite O)
    (read : BinaryWord S →ₗ[ZMod 2] BinaryWord O)
    (next : BinaryWord O → ConditionalProgram T X n) (u : BinaryWord (S ⊕ T)) :
    (tagged O hO read next).run u = (next (read (u ∘ Sum.inl))).run (u ∘ Sum.inr) := by
  simp only [tagged, run, run_embed, LinearMap.comp_apply]
  rfl

theorem consumes_tagged [Fintype S] [Fintype T] (O : Type) (hO : Finite O)
    (read : BinaryWord S →ₗ[ZMod 2] BinaryWord O)
    (next : BinaryWord O → ConditionalProgram T X n) (hn : ∀ o, (next o).Consumes univ) :
    (tagged O hO read next).Consumes univ := by
  refine ⟨subset_univ _, fun o => ?_⟩
  have he : (univ : Finset (S ⊕ T)) \ (univ : Finset S).map Function.Embedding.inl =
      (univ : Finset T).map Function.Embedding.inr := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_map]
    change (¬ (∃ a : S, Sum.inl a = x)) ↔ ∃ b : T, Sum.inr b = x
    cases x <;> simp
  rw [he]
  exact consumes_embed _ _ _ (hn o)

end ConditionalProgram
end Papers.LowTotalDegree.Tuple
