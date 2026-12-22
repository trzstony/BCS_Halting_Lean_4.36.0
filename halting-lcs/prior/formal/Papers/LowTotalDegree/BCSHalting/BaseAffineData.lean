module

public import Papers.LowTotalDegree.BCSHalting.BaseGameCompleteness
public import Papers.LowTotalDegree.BCSHalting.AffineProjectorTensor
public import Mathlib.Data.Finset.Sort

/-! Delete the last variable in each base row. The other bits determine the
deleted bit, so the base game's exact value is unchanged on affine coding. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseAffineData

open QuantumParallelRepetition AffineGameReuse BaseGame VerifierPerfectBits
open scoped BigOperators

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  {b : ℕ}

def pivot (D : Layout X V) (x : X) : V := (D.support x).max' (D.nonempty x)

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem pivot_mem (D : Layout X V) (x : X) : pivot D x ∈ D.support x :=
  Finset.max'_mem _ _

def free (D : Layout X V) (x : X) : Finset V := (D.support x).erase (pivot D x)

def var (D : Layout X V) (x : X) : Fin (free D x).card ≃ (free D x) :=
  ((free D x).orderIsoOfFin rfl).toEquiv

def ofBool (z : Bool) : ZMod 2 := if z then 1 else 0

@[simp] theorem zbit_ofBool (z : Bool) : zbit (ofBool z) = z := by cases z <;> decide

theorem zmod_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] theorem ofBool_zbit (z : ZMod 2) : ofBool (zbit z) = z := by
  rcases zmod_cases z with rfl | rfl <;> decide

theorem ofBool_inj : Function.Injective ofBool := fun _ _ h =>
  by simpa only [zbit_ofBool] using congrArg zbit h

def zsign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem zsign_add (a b : ZMod 2) : zsign (a + b) = zsign a * zsign b := by
  fin_cases a <;> fin_cases b <;> decide

@[simp] theorem zsign_ofBool (z : Bool) : zsign (ofBool z) = intSign z := by
  cases z <;> decide

theorem zsign_inj : Function.Injective zsign := by
  intro a b
  rcases zmod_cases a with rfl | rfl <;>
    rcases zmod_cases b with rfl | rfl <;> decide

omit [Fintype V] in
theorem intSign_prod (s : Finset V) (a : V → Bool) :
    (∏ j ∈ s, intSign (a j)) = zsign (∑ j ∈ s, ofBool (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp [zsign]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, zsign_add, ih, zsign_ofBool]

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem legal_iff (D : Layout X V) (x : X) (a : V → Bool) :
    legal D x a ↔ (∀ j, j ∉ D.support x → a j = false) ∧
      (∑ j ∈ D.support x, ofBool (a j)) = ofBool (D.rhs x) := by
  rw [legal, intSign_prod, ← zsign_ofBool, zsign_inj.eq_iff]

/-- Computable rational affine description from a finite ordered input. -/
abbrev data (D : Layout X V) : Data X V 1 where
  width x := (free D x).card
  weight := mass D
  nonnegative x j := by
    unfold mass
    split <;> positivity
  normalized := by exact_mod_cast mass_normalized D
  linear x j _ i := if j = pivot D x ∨ (var D x i).val = j then 1 else 0
  offset x j _ := if j = pivot D x then ofBool (D.rhs x) else 0

def encode (D : Layout X V) (x : X) (a : V → Bool) : Fin ((data D).width x) → ZMod 2 :=
  fun i => ofBool (a (var D x i).val)

def decode (D : Layout X V) (x : X) (a : Fin ((data D).width x) → ZMod 2) : V → Bool :=
  fun j => zbit ((data D).signedAnswer x j a 0)

theorem signed_pivot (D : Layout X V) (x : X) (a : Fin ((data D).width x) → ZMod 2) :
    (data D).signedAnswer x (pivot D x) a 0 = (∑ i, a i) + ofBool (D.rhs x) := by
  simp [Data.signedAnswer, data]

theorem signed_free (D : Layout X V) (x : X) (a : Fin ((data D).width x) → ZMod 2)
    (i : Fin ((data D).width x)) : (data D).signedAnswer x (var D x i).val a 0 = a i := by
  have hn := (Finset.mem_erase.mp (var D x i).property).1
  have he (j : Fin ((data D).width x)) : (var D x j).val = (var D x i).val ↔ j = i :=
    ⟨fun h => (var D x).injective (Subtype.ext h),
      fun h => congrArg (fun i => (var D x i).val) h⟩
  simp [Data.signedAnswer, data, hn, he]

theorem signed_outside (D : Layout X V) (x : X) (a : Fin ((data D).width x) → ZMod 2)
    (j : V) (hj : j ∉ D.support x) : (data D).signedAnswer x j a 0 = 0 := by
  have hn : j ≠ pivot D x := fun h => hj (h ▸ pivot_mem D x)
  have hl (i) : (var D x i).val ≠ j := fun h =>
    hj (h ▸ (Finset.mem_erase.mp (var D x i).property).2)
  simp [Data.signedAnswer, data, hn, hl]

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem sum_free (D : Layout X V) (x : X) (f : V → ZMod 2) :
    ∑ i, f (var D x i).val = ∑ j ∈ free D x, f j := by
  calc
    _ = ∑ j : free D x, f j.val := Fintype.sum_equiv (var D x) _ _ fun _ => rfl
    _ = _ := Finset.sum_attach _ f

theorem decode_legal (D : Layout X V) (x : X) (a : Fin ((data D).width x) → ZMod 2) :
    legal D x (decode D x a) := by
  apply (legal_iff D x _).mpr
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [decode, signed_outside D x a j hj]
    rfl
  · simp only [decode, ofBool_zbit]
    rw [← Finset.sum_erase_add _ _ (pivot_mem D x)]
    change (∑ j ∈ free D x, (data D).signedAnswer x j a 0) + _ = _
    rw [← sum_free D x, signed_pivot]
    simp only [signed_free, CharTwo.add_cancel_left]

theorem decode_encode (D : Layout X V) (x : X) (a : V → Bool) (ha : legal D x a) :
    decode D x (encode D x a) = a := by
  funext j
  by_cases hp : j = pivot D x
  · subst j
    rw [decode, signed_pivot]
    change zbit ((∑ i, ofBool (a (var D x i).val)) + _) = _
    rw [sum_free D x (fun j => ofBool (a j))]
    have hh := ((legal_iff D x a).mp ha).2
    rw [← Finset.sum_erase_add _ _ (pivot_mem D x)] at hh
    change (∑ k ∈ free D x, ofBool (a k)) + ofBool (a (pivot D x)) = _ at hh
    rw [← hh, CharTwo.add_cancel_left, zbit_ofBool]
  · by_cases hj : j ∈ D.support x
    · have hf : j ∈ free D x := Finset.mem_erase.mpr ⟨hp, hj⟩
      let i := (var D x).symm ⟨j, hf⟩
      have hi : (var D x i).val = j := congrArg Subtype.val ((var D x).apply_symm_apply ⟨j, hf⟩)
      rw [← hi, decode, signed_free, encode, zbit_ofBool]
    · rw [decode, signed_outside _ _ _ _ hj, ((legal_iff D x a).mp ha).1 j hj]
      rfl

theorem entangledValue_eq (D : Layout X V) (hb : ∀ x, (data D).width x ≤ b) :
    entangledValue (game D) = entangledValue (asGame (data D) hb) := by
  apply le_antisymm
  · refine OutcomeLegalize.value_le (fun x a => padBits (encode D x a))
      (fun _ c _ => ofBool c) rfl ?_
    intro x j a z _ hp
    obtain ⟨_, hl, hz⟩ := of_decide_eq_true hp
    apply (asGame_predicate_pad (data D) hb _ _ _ _).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have he : zbit ((data D).signedAnswer x j (encode D x a) 0) = z := by
      exact (congrFun (decode_encode D x a hl) j).trans hz
    exact (congrArg ofBool he).symm.trans (ofBool_zbit _)
  · refine OutcomeLegalize.value_le (fun x a => decode D x (restrictBits (hb x) a))
      (fun _ z => zbit (z 0)) rfl ?_
    intro x j a z hw he
    apply decide_eq_true
    exact ⟨incidence_of_weight_pos D hw, decode_legal D x _,
      congrArg zbit (((asGame_predicate (data D) hb _ _ _ _).mp he 0).symm)⟩

end Papers.LowTotalDegree.BCSHalting.BaseAffineData
