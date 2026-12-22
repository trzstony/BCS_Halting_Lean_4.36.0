module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
public import Papers.LowTotalDegree.EndToEnd
public import Mathlib.Algebra.CharP.Two

/-! The local branch uses one uniform affine line, a uniform ordered pair of
distinct nonzero word indices, and an independent uniform checked slot. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler

open ThreeVariableVerifierCore QuantumParallelRepetition
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype X] [Fintype Y] {k n : ℕ}

abbrev Index (F : Type) [Zero F] := {p : F × F // p ≠ 0}

abbrev DistinctPair (F : Type) [Zero F] := {p : Index F × Index F // p.1 ≠ p.2}

instance : Nonempty (DistinctPair F) :=
  ⟨⟨(⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h)⟩,
      ⟨(0, 1), fun h => one_ne_zero (congrArg Prod.snd h)⟩),
    fun h => one_ne_zero (congrArg (fun p => p.val.1) h)⟩⟩

abbrev Line (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :=
  {S // S ∈ EndToEnd.lines (F := F) (m := n)}

abbrev Draw (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :=
  Line F n × DistinctPair F × Fin 3

theorem line_nonempty (hn : 0 < n) : Nonempty (Line F n) := by
  refine ⟨⟨EndToEnd.line 0 1, EndToEnd.mem_lines.mpr ⟨0, 1, ?_, rfl⟩⟩⟩
  intro h
  exact one_ne_zero (congrFun h ⟨0, hn⟩)

/-- A fixed affine parametrization of each line. Neither local player is
given a separate random choice of parametrization. -/
noncomputable def base (l : Line F n) : Fin n → F :=
  (EndToEnd.mem_lines.mp l.property).choose

noncomputable def direction (l : Line F n) : Fin n → F :=
  (EndToEnd.mem_lines.mp l.property).choose_spec.choose

theorem direction_ne_zero (l : Line F n) : direction l ≠ 0 :=
  (EndToEnd.mem_lines.mp l.property).choose_spec.choose_spec.1

theorem line_eq (l : Line F n) : EndToEnd.line (base l) (direction l) = l.val :=
  (EndToEnd.mem_lines.mp l.property).choose_spec.choose_spec.2

noncomputable def point (l : Line F n) (z : F) : Fin n → F :=
  base l + z • direction l

theorem point_injective (l : Line F n) : Function.Injective (point l) :=
  EndToEnd.line_inj (direction_ne_zero l)

theorem point_mem (l : Line F n) (z : F) : point l z ∈ l.val := by
  rw [← line_eq]
  exact EndToEnd.mem_line.mpr ⟨z, rfl⟩

omit [Fintype F] [DecidableEq F] in
theorem pair_sum_ne_zero [CharP F 2] (p : DistinctPair F) : p.val.1.val + p.val.2.val ≠ 0 := by
  intro h
  apply p.property
  apply Subtype.ext
  exact Prod.ext (CharTwo.add_eq_zero.mp (congrArg Prod.fst h))
    (CharTwo.add_eq_zero.mp (congrArg Prod.snd h))

def third [CharP F 2] (p : DistinctPair F) : Index F :=
  ⟨p.val.1.val + p.val.2.val, pair_sum_ne_zero p⟩

def entry [CharP F 2] (p : DistinctPair F) (i : Fin 3) : Index F :=
  if i = 0 then p.val.1 else if i = 1 then p.val.2 else third p

omit [Fintype F] [DecidableEq F] in
theorem entry_injective [CharP F 2] (p : DistinctPair F) : Function.Injective (entry p) := by
  have h₀ : p.val.1 ≠ third p := by
    intro h
    apply p.val.2.property
    have he : p.val.1.val + p.val.2.val = p.val.1.val + 0 := by
      simpa only [third, add_zero] using (congrArg Subtype.val h).symm
    exact add_left_cancel he
  have h₁ : p.val.2 ≠ third p := by
    intro h
    apply p.val.1.property
    have he : p.val.1.val + p.val.2.val = 0 + p.val.2.val := by
      simpa only [third, zero_add] using (congrArg Subtype.val h).symm
    exact add_right_cancel he
  intro i j he
  fin_cases i <;> fin_cases j <;>
    simp_all [entry, p.property, Ne.symm p.property]

/-- The line's bit address before adding the local question label.
The right injection marks private slope variables. -/
noncomputable def address (l : Line F n) (u : Index F) :
    ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F :=
  if hr : u.val.1 = 0 then .inr ⟨u.val.2, fun hw => u.property (Prod.ext hr hw)⟩
  else .inl (point l (u.val.2 / u.val.1), ⟨u.val.1, hr⟩)

theorem address_injective (l : Line F n) : Function.Injective (address l) := by
  intro a b hab
  by_cases ha : a.val.1 = 0 <;> by_cases hb : b.val.1 = 0
  · have h : a.val.2 = b.val.2 := by
      have hh := Sum.inr.inj (by simpa only [address, dite_eq_left ha, dite_eq_left hb] using hab)
      exact congrArg Subtype.val hh
    exact Subtype.ext (Prod.ext (ha.trans hb.symm) h)
  · simp [address, ha, hb] at hab
  · simp [address, ha, hb] at hab
  · have hh : (point l (a.val.2 / a.val.1), (⟨a.val.1, ha⟩ : TraceIndex F)) =
        (point l (b.val.2 / b.val.1), ⟨b.val.1, hb⟩) :=
      Sum.inl.inj (by simpa only [address, dite_eq_right ha, dite_eq_right hb] using hab)
    have hr : a.val.1 = b.val.1 := congrArg (fun x => x.2.val) hh
    have hw := point_injective l (congrArg Prod.fst hh)
    rw [← hr] at hw
    exact Subtype.ext (Prod.ext hr ((div_left_inj₀ ha).mp hw))

/-- The two ways of turning a fixed-line address into an actual variable. -/
def leftAddress (D : AffineGameReuse.Data X Y k) (x : X)
    (l : Finset (Fin (D.width x + 1) → F)) :
    ((Fin (D.width x + 1) → F) × TraceIndex F) ⊕ TraceIndex F → Variable (F := F) D :=
  Sum.elim (fun p => left D x (Fin.init p.1) (p.1 (Fin.last _)) p.2) (leftSlope D x l)

def rightAddress (D : AffineGameReuse.Data X Y k) (y : Y) (l : Finset (Fin k → F)) :
    ((Fin k → F) × TraceIndex F) ⊕ TraceIndex F → Variable (F := F) D :=
  Sum.elim (fun p => right D y p.1 p.2) (rightSlope D y l)

omit [Fintype F] [DecidableEq F] in
theorem leftAddress_injective (D : AffineGameReuse.Data X Y k) (x : X)
    (l : Finset (Fin (D.width x + 1) → F)) : Function.Injective (leftAddress D x l) := by
  rintro (a | a) (b | b) h <;>
    simp only [leftAddress, Sum.elim_inl, Sum.elim_inr, left, leftSlope,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  · rcases a with ⟨p, r⟩
    rcases b with ⟨q, s⟩
    simp only [Prod.mk.injEq] at h
    apply congrArg Sum.inl
    refine Prod.ext ?_ h.2.2
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h.2.1
    · exact congrFun h.1 j
  · exact congrArg Sum.inr (congrArg Prod.snd h)

omit [Fintype F] [DecidableEq F] in
theorem rightAddress_injective (D : AffineGameReuse.Data X Y k) (y : Y)
    (l : Finset (Fin k → F)) : Function.Injective (rightAddress D y l) := by
  rintro (a | a) (b | b) h <;>
    simp only [rightAddress, Sum.elim_inl, Sum.elim_inr, right, rightSlope, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, true_and] at h
  · exact congrArg Sum.inl (Prod.ext h.1 h.2)
  · exact congrArg Sum.inr h

/-- A local equation is homogeneous, and uses exactly the three distinct
word indices specified by the punctured linearity test. -/
noncomputable def equation {V : Type} [CharP F 2] (l : Line F n) (p : DistinctPair F)
    (tag : ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → V) : Equation V :=
  (tag ∘ address l ∘ entry p, false)

theorem equation_injective {V : Type} [CharP F 2] (l : Line F n) (p : DistinctPair F)
    {tag : ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → V} (ht : Function.Injective tag) :
    Function.Injective (equation l p tag).1 :=
  ht.comp ((address_injective l).comp (entry_injective p))

end Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
