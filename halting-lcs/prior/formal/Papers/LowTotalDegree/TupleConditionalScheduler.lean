module

public import Papers.LowTotalDegree.TupleConditionalProgram
public import Papers.LowTotalDegree.TupleVerifierStageMaps
public import Papers.LowTotalDegree.TupleExecutableVerifier
import Mathlib.Tactic

/-! The staged sampler reads exactly the original eight-branch questions.
The schedules account for ignored seed bits and align all branch depths. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Finset

abbrev boolBinary : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

/-- The uniform three-bit register, in the executable checker's bit order. -/
def eightTagBits : (Fin 8) ≃ BinaryWord (Fin 3) :=
  exactCube3.trans ((Equiv.refl (Fin 3)).arrowCongr boolBinary)

/-- Field-vector wires are a single register indexed by a coordinate and a
prime-field digit. The output coordinate set may be empty. -/
def pointBitLinear {F K J : Type} [Field F] [Algebra (ZMod 2) F]
    (e : F ≃ₗ[ZMod 2] BinaryWord K) :
    (J → F) ≃ₗ[ZMod 2] BinaryWord (J × K) where
  toFun x p := e (x p.1) p.2
  invFun w i := e.symm (fun k => w (i,k))
  left_inv x := by funext i; exact e.symm_apply_apply (x i)
  right_inv w := by
    funext p
    exact congrFun (e.apply_symm_apply (fun k => w (p.1,k))) p.2
  map_add' x y := by funext p; change e (x p.1 + y p.1) p.2 = _; rw [map_add]; rfl
  map_smul' c x := by funext p; change e (c • x p.1) p.2 = _; rw [map_smul]; rfl

namespace ConditionalProgram

variable {S : Type} [Fintype S]

/-- Reveal an entire register in one stage. -/
def keep : ConditionalProgram S (BinaryWord S) 1 :=
  one S inferInstance LinearMap.id id

/-- Consume an entire register in one stage without any output bits. -/
def erase {X : Type} (x : X) : ConditionalProgram S X 1 :=
  one PEmpty inferInstance 0 (fun _ => x)

@[simp] theorem run_keep (w : BinaryWord S) : (keep (S := S)).run w = w := rfl
@[simp] theorem run_erase {X : Type} (x : X) (w : BinaryWord S) :
    (erase x).run w = x := rfl

variable [DecidableEq S]

theorem consumes_keep : (keep (S := S)).Consumes univ := consumes_one _ _ _ _
theorem consumes_erase {X : Type} (x : X) : (erase (S := S) x).Consumes univ :=
  consumes_one _ _ _ _

end ConditionalProgram

variable {S F K X Y : Type} [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K]
  [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {h ell : ℕ}

local notation "U" => BinaryWord S
local notation "I" => Fin h × K
local notation "Pt" => Fin h → F
local notation "R" => S ⊕ (I ⊕ I)
local notation "D" => max ell 2

/-- Tag, original random seed, raw direction, and checked point respectively.
No coordinate is reused between different registers. -/
abbrev FiveSeedIndex (S K : Type) (h : ℕ) :=
  Fin 3 ⊕ (S ⊕ ((Fin h × K) ⊕ (Fin h × K)))

/-- The fixed-v line representative is binary linear, including the zero
direction whose readout is the zero map on the entire point register. -/
def conditionalRepresentative (v : Pt) : Pt →ₗ[ZMod 2] Pt :=
  if hv : v = 0 then 0
  else (representativeLinear v (firstPivot v hv)).restrictScalars (ZMod 2)

@[simp] theorem conditionalRepresentative_apply (v z : Pt) :
    conditionalRepresentative v z =
      if hv : v = 0 then 0 else representativeLinear v (firstPivot v hv) z := by
  unfold conditionalRepresentative
  split <;> rfl

variable (e : F ≃ₗ[ZMod 2] BinaryWord K) (L : FiveLayout (Fin h))

/-- Direction is revealed before the linear map on the point is chosen. -/
def lineStages : ConditionalProgram (I ⊕ I) (Pt × Pt) 2 :=
  let p := pointBitLinear (J := Fin h) e
  tagged I inferInstance LinearMap.id fun v =>
    one I inferInstance
      (p.toLinearMap.comp ((conditionalRepresentative (p.symm v)).comp p.symm.toLinearMap))
      (fun r => (p.symm v, p.symm r))

omit [DecidableEq K] in
@[simp] theorem run_lineStages (w : BinaryWord (I ⊕ I)) :
    (lineStages e).run w =
      let z := (pointBitLinear e).symm (w ∘ Sum.inr)
      let v := (pointBitLinear e).symm (w ∘ Sum.inl)
      (v, conditionalRepresentative v z) := by
  simp [lineStages]

theorem consumes_lineStages : (lineStages (h := h) e).Consumes univ := by
  unfold lineStages
  exact consumes_tagged _ _ _ _ (fun _ => consumes_one _ _ _ _)

/-- Only the selected address coordinates are retained. The whole point
register participates in this stage; all other columns have coefficient zero. -/
def addressStage (i : Fin 5) :
    ConditionalProgram I (Fin (L.width i) → F) 1 :=
  let p := pointBitLinear (J := Fin h) e
  let y := pointBitLinear (J := Fin (L.width i)) e
  one (Fin (L.width i) × K) inferInstance
    (y.toLinearMap.comp
      (((addressReadoutLinear (L.address i)).restrictScalars (ZMod 2)).comp p.symm.toLinearMap))
    y.symm

omit [DecidableEq K] [DecidableEq F] in
@[simp] theorem run_addressStage (i : Fin 5) (w : BinaryWord I) :
    (addressStage e L i).run w = (pointBitLinear e).symm w ∘ L.address i := by
  simp [addressStage]

omit [DecidableEq F] in
theorem consumes_addressStage (i : Fin 5) :
    (addressStage e L i).Consumes univ := consumes_one _ _ _ _

/-- Canonical source-free seed reindexing for the executable eight-branch game. -/
def fiveSeedDrawEquiv : BinaryWord (FiveSeedIndex S K h) ≃ FiveDraw U F h where
  toFun w :=
    (fun i => w (Sum.inr (Sum.inl i)),
     (pointBitLinear e).symm (fun i => w (Sum.inr (Sum.inr (Sum.inr i)))),
     (pointBitLinear e).symm (fun i => w (Sum.inr (Sum.inr (Sum.inl i)))),
     eightTagBits.symm (w ∘ Sum.inl))
  invFun q := Sum.elim (eightTagBits q.2.2.2)
    (Sum.elim q.1 (Sum.elim (pointBitLinear e q.2.2.1) (pointBitLinear e q.2.1)))
  left_inv w := by
    funext p
    rcases p with t | (u | (v | z)) <;>
      simp [Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  right_inv q := by
    rcases q with ⟨u,z,v,t⟩
    simp [Sum.elim_inl, Sum.elim_inr, Function.comp_def]

variable (p₁ : ConditionalProgram S X ell) (p₂ : ConditionalProgram S Y ell)

local notation "Q" => FiveQuestion L U X Y F

/-- After reading the tag, choose the line, one of five prediction, or
a dummy program. In every branch the second register is raw v followed by z. -/
def aliceDataStages (t : Fin 8) : ConditionalProgram R Q D :=
  if ht₀ : t = 0 then
    ((keep (S := S)).padTo 2 (by decide) |>.parallel (lineStages e) |>.map
      (fun a => AliceView.line a.1 a.2.1 a.2.2)).padTo _ (le_max_right _ _)
  else if ht : t.val ≤ 5 then
    let i : Fin 5 := ⟨t.val - 1, by
      have hn : t.val ≠ 0 := fun he => ht₀ (Fin.ext he)
      omega⟩
    let q := ((erase (S := I) PUnit.unit).parallel (addressStage e L i)).map Prod.snd
    if h₁ : i = 0 then
      ((p₁.padTo D (le_max_left _ _)).parallel (q.padTo D (by omega))).map
        (fun a => AliceView.left a.1 (h₁ ▸ a.2))
    else if h₂ : i = 1 then
      ((p₂.padTo D (le_max_left _ _)).parallel (q.padTo D (by omega))).map
        (fun a => AliceView.right a.1 (h₂ ▸ a.2))
    else
      ((keep (S := S)).parallel q |>.map
        (fun a => AliceView.auxiliary i a.1 a.2)).padTo _ (by omega)
  else (erase (S := R) (AliceView.dummy t)).padTo _ (by omega)

/-- Bob's data stages keep precisely the source seed and z. In particular
the raw direction is consumed, even though it has no output bits. -/
def bobDataStages : ConditionalProgram R (U × Pt) D :=
  ((keep (S := S)).parallel ((erase (S := I) PUnit.unit).parallel (keep (S := I))) |>.map
    (fun a => (a.1, (pointBitLinear e).symm a.2.2))).padTo _ (by omega)

/-- The tag is output by Alice's first stage. A tag code determines later
stages, and terminal packaging only converts the observed data to a question. -/
def aliceQuestionStages : ConditionalProgram (FiveSeedIndex S K h) Q (D + 1) :=
  tagged (Fin 3) inferInstance LinearMap.id (fun t => aliceDataStages e L p₁ p₂
    (eightTagBits.symm t))

/-- Bob's first stage consumes all three tag bits with the zero map into the
empty output register. His continuation does not depend on the tag. -/
def bobQuestionStages : ConditionalProgram (FiveSeedIndex S K h) (U × Pt) (D + 1) :=
  tagged PEmpty inferInstance 0 (fun _ => bobDataStages (ell := ell) e)

omit [DecidableEq F] in
@[simp] theorem run_bobQuestionStages (w : BinaryWord (FiveSeedIndex S K h)) :
    (bobQuestionStages (ell := ell) e).run w = ((fiveSeedDrawEquiv e w).1,
      (fiveSeedDrawEquiv e w).2.1) := by
  simp [bobQuestionStages, bobDataStages, fiveSeedDrawEquiv, Function.comp_def]

omit [DecidableEq F] in
theorem consumes_bobQuestionStages :
    (bobQuestionStages (S := S) (h := h) (ell := ell) e).Consumes univ := by
  unfold bobQuestionStages bobDataStages
  apply consumes_tagged
  intro _
  apply consumes_padTo
  apply consumes_map
  rw [← joinedMask_univ]
  apply consumes_parallel (hp := consumes_keep)
  rw [← joinedMask_univ]
  exact consumes_parallel _ _ _ _ (consumes_erase _) consumes_keep

theorem consumes_aliceQuestionStages (hp₁ : p₁.Consumes univ) (hp₂ : p₂.Consumes univ) :
    (aliceQuestionStages e L p₁ p₂).Consumes univ := by
  unfold aliceQuestionStages
  apply consumes_tagged
  intro t
  unfold aliceDataStages
  split
  · apply consumes_padTo
    apply consumes_map
    rw [← joinedMask_univ]
    exact consumes_parallel _ _ _ _ (consumes_padTo _ _ _ _ consumes_keep) (consumes_lineStages e)
  next ht₀ =>
    split
    next ht =>
      have hq : (((erase (S := I) PUnit.unit).parallel
          (addressStage e L ⟨(eightTagBits.symm t).val - 1, by
            have hn : (eightTagBits.symm t).val ≠ 0 := fun he => ht₀ (Fin.ext he)
            omega⟩)).map Prod.snd).Consumes univ := by
        apply consumes_map
        rw [← joinedMask_univ]
        exact consumes_parallel _ _ _ _ (consumes_erase _) (consumes_addressStage _ _ _)
      dsimp only
      split
      · apply consumes_map
        rw [← joinedMask_univ]
        exact consumes_parallel _ _ _ _ (consumes_padTo _ _ _ _ hp₁)
          (consumes_padTo _ _ _ _ hq)
      · split
        · apply consumes_map
          rw [← joinedMask_univ]
          exact consumes_parallel _ _ _ _ (consumes_padTo _ _ _ _ hp₂)
            (consumes_padTo _ _ _ _ hq)
        · apply consumes_padTo
          apply consumes_map
          rw [← joinedMask_univ]
          exact consumes_parallel _ _ _ _ consumes_keep hq
    · exact consumes_padTo _ _ _ _ (consumes_erase _)

theorem run_aliceQuestionStages (w : BinaryWord (FiveSeedIndex S K h)) :
    (aliceQuestionStages e L p₁ p₂).run w =
      let q := fiveSeedDrawEquiv e w
      fiveAliceQuestion L p₁.run p₂.run q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  classical
  have htag : eightTagBits.symm (w ∘ Sum.inl) = (fiveSeedDrawEquiv e w).2.2.2 := rfl
  simp only [aliceQuestionStages, run_tagged, LinearMap.id_apply, htag]
  unfold aliceDataStages fiveAliceQuestion
  split
  · simp only [run_padTo, run_map, run_parallel, run_keep, run_lineStages,
      conditionalRepresentative_apply, fiveSeedDrawEquiv, Equiv.coe_fn_mk, Function.comp_def]
    split <;> rename_i hv <;> simp [hv]
  · split
    · dsimp only
      unfold predictionView
      split
      · simp [fiveSeedDrawEquiv, Function.comp_def]
      · split <;> simp [fiveSeedDrawEquiv, Function.comp_def]
    · simp

/-- The output question pair is realized by fresh-block programs of exactly
the stated padded depth, on the same uniform binary seed. -/
theorem conditionalLinear_fiveQuestions (hp₁ : p₁.Consumes univ) (hp₂ : p₂.Consumes univ) :
    ∃ (P : ConditionalProgram (FiveSeedIndex S K h) Q (1 + max ell 2))
      (Q' : ConditionalProgram (FiveSeedIndex S K h) (U × Pt) (1 + max ell 2)),
      P.Consumes univ ∧ Q'.Consumes univ ∧ ∀ w : BinaryWord (FiveSeedIndex S K h),
        let q := fiveSeedDrawEquiv e w
        P.run w = fiveAliceQuestion L p₁.run p₂.run q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        Q'.run w = (q.1, q.2.1) := by
  rw [Nat.add_comm 1]
  exact ⟨aliceQuestionStages e L p₁ p₂, bobQuestionStages e,
    consumes_aliceQuestionStages e L p₁ p₂ hp₁ hp₂, consumes_bobQuestionStages e,
    fun w => ⟨run_aliceQuestionStages e L p₁ p₂ w, run_bobQuestionStages e w⟩⟩

end Papers.LowTotalDegree.Tuple
