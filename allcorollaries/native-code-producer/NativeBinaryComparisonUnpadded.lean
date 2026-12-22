import NativeIncidencePullback
import Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison
import Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryCompleteness
import Papers.LowTotalDegree.BCSHalting.UniformMaskPrefix

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeBinaryComparison
noncomputable section
open Papers.LowTotalDegree.BCSHalting
open Matrix QuantumParallelRepetition AffineGameReuse SampledComparisonGame
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {k b : ℕ}
abbrev F₂ := ZMod 2
abbrev Bits (n : ℕ) := Fin n → F₂

abbrev URow (D : Data X Y k) :=
  Σ x : X, Y × Bits (D.width x) × Bits k

abbrev UKey (D : Data X Y k) :=
  (Σ x : X, Bits (D.width x)) ⊕ ((Σ x : X, Bits (D.width x)) ⊕ (Y × Bits k))

def trimRow (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    ComparisonRowSampling.Row X Y F₂ b k → URow D
  | ((x,y),h,s) => ⟨x,y,UniformMaskPrefix.restrict (hb x) h,s⟩

def trimKey (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    ComparisonRowSampling.Key X Y F₂ b k → UKey D
  | .inl (x,h) => .inl ⟨x,UniformMaskPrefix.restrict (hb x) h⟩
  | .inr (.inl (x,h)) => .inr (.inl ⟨x,UniformMaskPrefix.restrict (hb x) h⟩)
  | .inr (.inr ys) => .inr (.inr ys)

def extendRow (D : Data X Y k) (r : URow D) :
    ComparisonRowSampling.Row X Y F₂ b k :=
  ((r.1,r.2.1),padBits r.2.2.1,r.2.2.2)

def extendKey (D : Data X Y k) : UKey D → ComparisonRowSampling.Key X Y F₂ b k
  | .inl ⟨x,h⟩ => .inl (x,padBits h)
  | .inr (.inl ⟨x,h⟩) => .inr (.inl (x,padBits h))
  | .inr (.inr ys) => .inr (.inr ys)

def uslot {D : Data X Y k} (v : UKey D) : Fin 3 :=
  v.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

def uname (D : Data X Y k) (r : URow D) (i : Fin 3) : UKey D :=
  if i = 0 then .inl ⟨r.1,r.2.2.1⟩
  else if i = 1 then .inr (.inl ⟨r.1,r.2.2.1 + (D.linear r.1 r.2.1).transpose.mulVec r.2.2.2⟩)
  else .inr (.inr (r.2.1,r.2.2.2))

def urhs (D : Data X Y k) (r : URow D) : Bool :=
  decide (D.offset r.1 r.2.1 ⬝ᵥ r.2.2.2 ≠ 0)

theorem uslot_name (D : Data X Y k) (r : URow D) (i : Fin 3) :
    uslot (uname D r i) = i := by fin_cases i <;> rfl

theorem row_distinct (D : Data X Y k) (r : URow D) : Function.Injective (uname D r) := by
  intro i j h
  simpa only [uslot_name] using congrArg uslot h

theorem trimKey_name (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (r : ComparisonRowSampling.Row X Y F₂ b k) (i : Fin 3) :
    trimKey D hb (ComparisonRowSampling.name (paddedLinear (F := F₂) D) r i) =
      uname D (trimRow D hb r) i := by
  rcases r with ⟨⟨x,y⟩,h,s⟩
  fin_cases i
  · rfl
  · have he := ConcreteComparisonVerifier.restrict_shift (F := F₂) D hb x y h s
    change Sum.inr (Sum.inl (⟨x, _⟩ : Σ x : X, Bits (D.width x))) =
      Sum.inr (Sum.inl (⟨x, _⟩ : Σ x : X, Bits (D.width x)))
    rw [he]
    rfl
  · rfl

theorem trim_rhs (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (r : ComparisonRowSampling.Row X Y F₂ b k) :
    ComparisonFiberGame.rhs D (1 : F₂) r = urhs D (trimRow D hb r) :=
  HaltingLCSBinaryComparison.rhs_eq_binary_dot D r

def rowMass (D : Data X Y k) (r : URow D) : ℚ :=
  D.weight r.1 r.2.1 / Fintype.card (Bits (D.width r.1)) / Fintype.card (Bits k)

theorem rowMass_nonneg (D : Data X Y k) (r : URow D) : 0 ≤ rowMass D r := by
  unfold rowMass
  positivity [D.nonnegative r.1 r.2.1]

theorem rowMass_total (D : Data X Y k) : ∑ r, rowMass D r = 1 := by
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rw [← D.normalized]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (∑ _h : Bits (D.width x), ∑ _s : Bits k,
    D.weight x y / Fintype.card (Bits (D.width x)) / Fintype.card (Bits k)) = D.weight x y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc (n : ℕ) : (Fintype.card (Bits n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hc]

def umass (D : Data X Y k) (r : Fin 3 × URow D) : ℝ := (rowMass D r.2 : ℝ) / 3

theorem umass_total (D : Data X Y k) : ∑ r, umass D r = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [umass, ← Finset.sum_div, ← Rat.cast_sum, rowMass_total, Rat.cast_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

def ugame (D : Data X Y k) : Game (URow D) (UKey D) Answer Bool :=
  SampledComparisonGame.game (umass D) (fun r => by unfold umass; positivity [rowMass_nonneg D r.2])
    (umass_total D) Prod.snd (fun a => uname D a.2 a.1) (urhs D) (fun _ => uslot)

theorem sum_umass (D : Data X Y k) (f : Fin 3 × URow D → ℝ) :
    ∑ a, umass D a * f a =
      (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ x, ∑ y, (D.weight x y : ℝ) *
        ((Fintype.card (Bits k) : ℝ)⁻¹ * ∑ s : Bits k,
          ((Fintype.card (Bits (D.width x)) : ℝ)⁻¹ * ∑ h, f (i,⟨x,y,h,s⟩))) := by
  simp only [umass, rowMass, Fintype.sum_prod_type, Fintype.sum_sigma, Rat.cast_div,
    Rat.cast_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun h _ => by ring

theorem trim_law (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (f : Fin 3 × URow D → ℝ) :
    (∑ a : Fin 3 × ComparisonRowSampling.Row X Y F₂ b k,
      ComparisonFiberGame.mass D a * f (a.1,trimRow D hb a.2)) =
      ∑ a, umass D a * f a := by
  rw [sum_umass]
  unfold ComparisonFiberGame.mass
  rw [ComparisonRowSampling.sum_weight]
  apply congrArg ((1 / 3 : ℝ) * ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  apply congrArg ((D.weight x y : ℝ) * ·)
  apply congrArg ((Fintype.card (Bits k) : ℝ)⁻¹ * ·)
  exact Finset.sum_congr rfl fun s _ =>
    UniformMaskPrefix.uniform_restrict (hb x) (fun h => f (i,⟨x,y,h,s⟩))

theorem unpadded_le (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    entangledValue (ugame D) ≤ entangledValue (HaltingLCSBinaryComparison.binaryGame D b) := by
  classical
  apply IncidencePullback.value_le (HaltingLCSBinaryComparison.binaryGame D b) (ugame D)
    (trimRow D hb) (trimKey D hb) (ComparisonFiberGame.mass D)
    Prod.snd (fun a => ComparisonRowSampling.name (paddedLinear D) a.2 a.1) rfl
  · funext x y
    change pushedWeight (umass D) Prod.snd (fun a => uname D a.2 a.1) x y =
      pushedWeight (ComparisonFiberGame.mass D) (trimRow D hb ∘ Prod.snd)
        (trimKey D hb ∘ fun a => ComparisonRowSampling.name (paddedLinear D) a.2 a.1) x y
    unfold pushedWeight
    let f (a : Fin 3 × URow D) : ℝ := if a.2 = x ∧ uname D a.2 a.1 = y then 1 else 0
    calc
      _ = ∑ a : Fin 3 × URow D, umass D a * f a := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i.2 = x ∧ uname D i.2 i.1 = y <;> simp [f,h]
      _ = ∑ a : Fin 3 × ComparisonRowSampling.Row X Y F₂ b k,
          ComparisonFiberGame.mass D a * f (a.1,trimRow D hb a.2) := (trim_law D hb f).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Function.comp_apply, trimKey_name]
        by_cases h : trimRow D hb a.2 = x ∧ uname D (trimRow D hb a.2) a.1 = y <;> simp [f,h]
  · intro i a b
    change decide (parity3 a = ComparisonFiberGame.rhs D (1 : F₂) i.2 ∧
      responseAtSlot a (ComparisonFiberGame.slot (ComparisonRowSampling.name (paddedLinear D) i.2 i.1)) = b) = _
    simp only [ugame, SampledComparisonGame.game, trim_rhs D hb, ComparisonFiberGame.slot_name (paddedLinear D) i,
      trimKey_name, uslot_name]

theorem unpadded_sound (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (hbase : entangledValue (asGame D hb) ≤ 1 / 1000000) :
    entangledValue (ugame D) ≤ 9135 / 10000 :=
  (unpadded_le D hb).trans (HaltingLCSBinaryComparison.value_le_9135 D hb hbase)

end
end HaltingLCS.NativeBinaryComparison
#print axioms HaltingLCS.NativeBinaryComparison.unpadded_sound
