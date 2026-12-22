module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseExactGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitRational
import Mathlib.Tactic

/-! The additive completion of the code-game relations. An original symbol
is always indexed by its question and mask name, not by its label.
Every partial sum is fresh for its original name and cutoff. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeNamedPresentation

open CVYBase CVYFullWordWalk ENNReal
open scoped BigOperators

variable {Γ G R : Type} {n : ℕ}

abbrev LongName (v : Γ → Binary n) := {g : Γ // 2 ≤ weight (v g)}

inductive Generator (v : Γ → Binary n)
  | original (g : Γ)
  | basis (i : Fin n)
  | auxiliary (g : LongName v) (j : Fin (n + 1))
  deriving DecidableEq, Fintype

inductive ExtraIndex (v : Γ → Binary n)
  | square (i : Fin n)
  | commute (i j : Fin n)
  | anchor (g : LongName v)
  | step (g : LongName v) (i : Fin n)
  | finish (g : Γ)
  deriving DecidableEq, Fintype

instance (v : Γ → Binary n) [Nonempty (Fin n)] : Nonempty (ExtraIndex v) :=
  Nonempty.map ExtraIndex.square inferInstance

def generatorLabel (v : Γ → Binary n) : Generator v → Binary n
  | .original g => v g
  | .basis i => standard i
  | .auxiliary g j => prefixVector (v g.val) j.val

/-- The original Fourier word is copied literally except for its common
inclusion into the enlarged alphabet. -/
def liftWord (v : Γ → Binary n) (r : Word Γ) : Word (Generator v) :=
  r.map fun a => (.original a.1, a.2)

@[simp] theorem liftWord_length (v : Γ → Binary n) (r : Word Γ) :
    (liftWord v r).length = r.length := List.length_map _

theorem eval_liftWord [Group G] (v : Γ → Binary n) (U : Generator v → G) (r : Word Γ) :
    eval U (liftWord v r) = eval (fun g => U (.original g)) r := by
  simp only [liftWord, eval, List.map_map]
  rfl

def singleIndex (a : Binary n) (h : weight a = 1) : Fin n :=
  (support a).min' (Finset.card_pos.mp (show 0 < weight a by omega))

theorem singleIndex_spec (a : Binary n) (h : weight a = 1) :
    standard (singleIndex a h) = a := by
  obtain ⟨i, hi⟩ := weight_one_standard h
  have hm : singleIndex a h ∈ support a := Finset.min'_mem _ _
  have hmem : standard i (singleIndex a h) ≠ 0 := hi ▸ mem_support.mp hm
  have he : singleIndex a h = i := by
    by_contra hn
    exact hmem (standard_apply_other hn)
  simpa only [he] using hi.symm

def finishWord (v : Γ → Binary n) (g : Γ) : Word (Generator v) :=
  if hz : v g = 0 then [(.original g, false)]
  else if h : weight (v g) = 1 then
    [(.original g, false), (.basis (singleIndex (v g) h), true)]
  else
    [(.original g, false), (.auxiliary ⟨g, by
      have hp := weight_pos_iff.mpr hz
      omega⟩ (Fin.last n), true)]

def stepLetter (v : Γ → Binary n) (g : LongName v) (i : Fin n) : Word (Generator v) :=
  if v g.val i = 0 then [] else [(.basis i, false)]

def extraWord (v : Γ → Binary n) : ExtraIndex v → Word (Generator v)
  | .square i => [(.basis i, false), (.basis i, false)]
  | .commute i j => [(.basis i, false), (.basis j, false), (.basis i, true), (.basis j, true)]
  | .anchor g => [(.auxiliary g 0, false)]
  | .step g i => [(.auxiliary g i.castSucc, false)] ++ stepLetter v g i ++
      [(.auxiliary g i.succ, true)]
  | .finish g => finishWord v g

theorem extraWord_length (v : Γ → Binary n) (s : ExtraIndex v) :
    (extraWord v s).length ≤ 4 := by
  cases s
  · simp [extraWord]
  · simp [extraWord]
  · simp [extraWord]
  · simp only [extraWord, List.length_append, List.length_cons, List.length_nil, stepLetter]
    split <;> simp
  · simp only [extraWord, finishWord]
    split
    · simp
    · split <;> simp

theorem stepLabel (a : Binary n) (i : Fin n) :
    (Multiplicative.ofAdd (prefixVector a i.val)) *
      (if a i = 0 then 1 else Multiplicative.ofAdd (standard i)) =
      Multiplicative.ofAdd (prefixVector a (i.val + 1)) := by
  by_cases hi : a i = 0
  · simp only [hi, ite_true, mul_one]
    congr 1
    simp [prefix_step a i, hi]
  · simp only [hi, ite_false]
    change Multiplicative.ofAdd (prefixVector a i.val + standard i) = _
    rw [prefix_step_nonzero a i (mem_support.mpr hi)]

theorem eval_stepLetter [Group G] (v : Γ → Binary n) (U : Generator v → G)
    (g : LongName v) (i : Fin n) :
    eval U (stepLetter v g i) = if v g.val i = 0 then 1 else U (.basis i) := by
  by_cases hi : v g.val i = 0 <;> simp [stepLetter, hi, eval, signed]

theorem eval_extraStep [Group G] (v : Γ → Binary n) (U : Generator v → G)
    (g : LongName v) (i : Fin n) :
    eval U (extraWord v (.step g i)) =
      (U (.auxiliary g i.castSucc) *
        (if v g.val i = 0 then 1 else U (.basis i))) * (U (.auxiliary g i.succ))⁻¹ := by
  rw [extraWord, eval_append, eval_append, eval_stepLetter]
  simp [eval, signed]

theorem extraWord_trivial (v : Γ → Binary n) (s : ExtraIndex v) :
    eval (fun g => Multiplicative.ofAdd (generatorLabel v g)) (extraWord v s) = 1 := by
  cases s with
  | square i =>
    simpa [extraWord, eval, signed, generatorLabel] using
      congrArg Multiplicative.ofAdd (vector_add_self (standard i))
  | commute i j =>
    simp [extraWord, eval, signed, generatorLabel, mul_comm]
  | anchor g => simp [extraWord, eval, signed, generatorLabel]
  | step g i =>
    rw [eval_extraStep]
    simp only [generatorLabel]
    exact mul_inv_eq_one.mpr (stepLabel (v g.val) i)
  | finish g =>
    simp only [extraWord, finishWord]
    split
    · rename_i hz
      simp [eval, signed, generatorLabel, hz]
    · split
      · rename_i h
        simp [eval, signed, generatorLabel, singleIndex_spec (v g) h]
      · simp [eval, signed, generatorLabel]

/-- Any exact solution of the added relations descends to the binary
vector group, including agreement with every distinct original name. -/
theorem exactSolution [Group G] (v : Γ → Binary n) (U : Generator v → G)
    (hrel : ∀ s : ExtraIndex v, eval U (extraWord v s) = 1) :
    ∃ ρ : Multiplicative (Binary n) →* G,
      ∀ s, ρ (Multiplicative.ofAdd (generatorLabel v s)) = U s := by
  let ub : Fin n → G := fun i => U (.basis i)
  have hs (i : Fin n) : ub i * ub i = 1 := by
    simpa [extraWord, eval, signed, ub] using hrel (.square i)
  have hc (i j : Fin n) : Commute (ub i) (ub j) := by
    change ub i * ub j = ub j * ub i
    apply eq_of_mul_inv_eq_one
    simpa [extraWord, eval, signed, ub, _root_.mul_inv_rev, mul_assoc] using hrel (.commute i j)
  let ρ := homFromBasis ub hs hc
  have hb (i : Fin n) : ρ (Multiplicative.ofAdd (standard i)) = U (.basis i) :=
    homFromBasis_standard ub hs hc i
  have ha (g : LongName v) (j : Fin (n + 1)) :
      ρ (Multiplicative.ofAdd (prefixVector (v g.val) j.val)) = U (.auxiliary g j) := by
    induction j using Fin.induction with
    | zero =>
      have h := hrel (.anchor g)
      have hzero : Multiplicative.ofAdd (0 : Binary n) = 1 := rfl
      simp only [Fin.val_zero, prefix_zero, hzero, map_one]
      simpa [extraWord, eval, signed] using h.symm
    | succ i ih =>
      have hh := hrel (.step g i)
      rw [eval_extraStep] at hh
      have hh := eq_of_mul_inv_eq_one hh
      have hf :
        ρ (if v g.val i = 0 then 1 else Multiplicative.ofAdd (standard i)) =
          if v g.val i = 0 then 1 else U (.basis i) := by
        split <;> simp [hb]
      change ρ (Multiplicative.ofAdd (prefixVector (v g.val) (i.val + 1))) = _
      rw [← stepLabel (v g.val) i, map_mul, hf, ← hh]
      exact congrArg (fun x => x * (if v g.val i = 0 then 1 else U (.basis i))) ih
  refine ⟨ρ, fun s => ?_⟩
  cases s with
  | basis i => exact hb i
  | auxiliary g j => exact ha g j
  | original g =>
    have h := hrel (.finish g)
    simp only [extraWord, finishWord] at h
    change ρ (Multiplicative.ofAdd (v g)) = U (.original g)
    split at h
    · rename_i hz
      have hzero : Multiplicative.ofAdd (0 : Binary n) = 1 := rfl
      rw [hz, hzero, map_one]
      simpa [eval, signed] using h.symm
    · split at h
      · rename_i h₁
        have hv := hb (singleIndex (v g) h₁)
        rw [singleIndex_spec (v g) h₁] at hv
        exact hv.trans (eq_of_mul_inv_eq_one (by simpa [eval, signed] using h)).symm
      · rename_i hz h₁
        let g' : LongName v := ⟨g, by
          have hp := weight_pos_iff.mpr hz
          omega⟩
        have hv := ha g' (Fin.last n)
        rw [Fin.val_last, prefix_full] at hv
        exact hv.trans (eq_of_mul_inv_eq_one (by simpa [eval, signed, g'] using h)).symm

/-- The literally emitted relator words, before passage to the free group. -/
def word (v : Γ → Binary n) (fourier : R → Word Γ) :
    R ⊕ ExtraIndex v → Word (Generator v)
  | .inl i => liftWord v (fourier i)
  | .inr i => extraWord v i

theorem word_length (v : Γ → Binary n) (fourier : R → Word Γ)
    (hlen : ∀ i, (fourier i).length ≤ 4) (s : R ⊕ ExtraIndex v) :
    (word v fourier s).length ≤ 4 := by
  cases s with
  | inl i => simpa [word] using hlen i
  | inr i => exact extraWord_length v i

def freeWord (r : Word Γ) : FreeGroup Γ := FreeGroup.mk (r.map flip)

theorem freeWord_eval [Group G] (U : Γ → G) (r : Word Γ) :
    FreeGroup.lift U (freeWord r) = eval U r := by
  rw [freeWord, FreeGroup.lift_mk, eval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  rcases a with ⟨v, b⟩
  cases b <;> rfl

def relators (v : Γ → Binary n) (fourier : R → Word Γ) :
    Set (FreeGroup (Generator v)) := Set.range (fun s => freeWord (word v fourier s))

/-- The quotient by all additional and all valid Fourier words is exactly
the binary vector group, with the prescribed labels on every symbol. -/
theorem presentedGroup_identification (v : Γ → Binary n) (fourier : R → Word Γ)
    (hvalid : ∀ i, eval (fun g => Multiplicative.ofAdd (v g)) (fourier i) = 1) :
    ∃ e : PresentedGroup (relators v fourier) ≃* Multiplicative (Binary n),
      ∀ s, e (PresentedGroup.of s) = Multiplicative.ofAdd (generatorLabel v s) := by
  let rel := relators v fourier
  let V := fun g => Multiplicative.ofAdd (generatorLabel v g)
  have hV (r : FreeGroup (Generator v)) (hr : r ∈ rel) : FreeGroup.lift V r = 1 := by
    obtain ⟨s, rfl⟩ := hr
    rw [freeWord_eval]
    cases s with
    | inl i => rw [word, eval_liftWord]; exact hvalid i
    | inr i => exact extraWord_trivial v i
  let p : PresentedGroup rel →* Multiplicative (Binary n) := PresentedGroup.toGroup hV
  let f : Generator v → PresentedGroup rel := PresentedGroup.of
  have hfrel (s : ExtraIndex v) : eval f (extraWord v s) = 1 := by
    rw [← freeWord_eval]
    have h := PresentedGroup.one_of_mem (show freeWord (extraWord v s) ∈ rel from
      ⟨Sum.inr s, rfl⟩)
    have hf : FreeGroup.lift f = PresentedGroup.mk rel := by
      apply MonoidHom.ext
      intro x
      exact (FreeGroup.lift_unique (PresentedGroup.mk rel) (fun _ => rfl) (x := x)).symm
    rwa [hf]
  obtain ⟨b, hb⟩ := exactSolution v f hfrel
  have hbp : b.comp p = MonoidHom.id (PresentedGroup rel) := by
    apply PresentedGroup.ext
    intro x
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact hb x
  have hpb : p.comp b = MonoidHom.id (Multiplicative (Binary n)) := by
    apply basisHom_ext
    intro i
    let s : Generator v := .basis i
    change p (b (Multiplicative.ofAdd (generatorLabel v s))) =
      Multiplicative.ofAdd (generatorLabel v s)
    rw [hb s, PresentedGroup.toGroup.of]
  let e : PresentedGroup rel ≃* Multiplicative (Binary n) :=
    { toFun := p
      invFun := b
      left_inv := fun x => DFunLike.congr_fun hbp x
      right_inv := fun x => DFunLike.congr_fun hpb x
      map_mul' := p.map_mul }
  refine ⟨e, ?_⟩
  intro s
  change p (PresentedGroup.of s) = _
  exact PresentedGroup.toGroup.of hV (x := s)

section Counts

def generatorEquiv (v : Γ → Binary n) :
    Generator v ≃ Γ ⊕ (Fin n ⊕ (LongName v × Fin (n + 1))) where
  toFun
    | .original g => .inl g
    | .basis i => .inr (.inl i)
    | .auxiliary g j => .inr (.inr (g, j))
  invFun
    | .inl g => .original g
    | .inr (.inl i) => .basis i
    | .inr (.inr (g, j)) => .auxiliary g j
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with g | (i | ⟨g, j⟩) <;> rfl

def extraIndexEquiv (v : Γ → Binary n) :
    ExtraIndex v ≃ Fin n ⊕ ((Fin n × Fin n) ⊕
      (LongName v ⊕ ((LongName v × Fin n) ⊕ Γ))) where
  toFun
    | .square i => .inl i
    | .commute i j => .inr (.inl (i, j))
    | .anchor g => .inr (.inr (.inl g))
    | .step g i => .inr (.inr (.inr (.inl (g, i))))
    | .finish g => .inr (.inr (.inr (.inr g)))
  invFun
    | .inl i => .square i
    | .inr (.inl (i, j)) => .commute i j
    | .inr (.inr (.inl g)) => .anchor g
    | .inr (.inr (.inr (.inl (g, i)))) => .step g i
    | .inr (.inr (.inr (.inr g))) => .finish g
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with i | (⟨i, j⟩ | (g | (⟨g, i⟩ | g))) <;> rfl

theorem card_generator_le [Fintype Γ] (v : Γ → Binary n) :
    Fintype.card (Generator v) ≤ n + Fintype.card Γ * (n + 2) := by
  rw [Fintype.card_congr (generatorEquiv v)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  have h := Fintype.card_le_of_injective (fun g : LongName v => g.val) Subtype.val_injective
  calc
    _ ≤ Fintype.card Γ + (n + Fintype.card Γ * (n + 1)) := by gcongr
    _ = _ := by ring

theorem card_extraIndex_le [Fintype Γ] (v : Γ → Binary n) :
    Fintype.card (ExtraIndex v) ≤ n + n * n + Fintype.card Γ * (n + 2) := by
  rw [Fintype.card_congr (extraIndexEquiv v)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  have h := Fintype.card_le_of_injective (fun g : LongName v => g.val) Subtype.val_injective
  calc
    _ ≤ n + (n * n + (Fintype.card Γ + (Fintype.card Γ * n + Fintype.card Γ))) := by gcongr
    _ = _ := by ring

end Counts

section Law

variable [Fintype Γ]

omit [Fintype Γ] in
theorem extraIndex_nonempty_of_name (v : Γ → Binary n) [Nonempty Γ] :
    Nonempty (ExtraIndex v) := Nonempty.map ExtraIndex.finish inferInstance

/-- Toss a fair coin, then draw the given Fourier word or a uniform
occurrence of the added exact relations. Equal words retain the total
mass of their occurrences. -/
def completedLaw (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ)) : PMF (Word (Generator v)) :=
  (CVY.bitUniform Bool).bind fun b =>
    if b then (CVY.bitUniform (ExtraIndex v)).map (extraWord v) else p.map (liftWord v)

theorem completedLaw_apply (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ)) (r : Word (Generator v)) :
    completedLaw v p r = (2 : ENNReal)⁻¹ * (p.map (liftWord v)) r +
      (2 : ENNReal)⁻¹ * ((CVY.bitUniform (ExtraIndex v)).map (extraWord v)) r := by
  simp [completedLaw, PMF.bind_apply, tsum_fintype, add_comm]

theorem completedLaw_support (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ)) :
    (completedLaw v p).support = liftWord v '' p.support ∪ Set.range (extraWord v) := by
  ext r
  rw [completedLaw, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨b, _, hb⟩
    cases b
    · exact Or.inl (by simpa only [Bool.false_eq_true, ite_false, PMF.support_map] using hb)
    · have hm := (PMF.mem_support_map_iff _ _ _).mp (show r ∈
          ((CVY.bitUniform (ExtraIndex v)).map (extraWord v)).support from hb)
      exact Or.inr ⟨hm.choose, hm.choose_spec.2⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨false, by simp [PMF.mem_support_iff], ?_⟩
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    · refine ⟨true, by simp [PMF.mem_support_iff], ?_⟩
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨i, by simp [PMF.mem_support_iff], rfl⟩

theorem completedLaw_support_finite (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ)) (hp : p.support.Finite) : (completedLaw v p).support.Finite := by
  rw [completedLaw_support]
  exact (hp.image _).union (Set.finite_range _)

theorem completedLaw_length (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ)) (hlen : ∀ r ∈ p.support, r.length ≤ 4)
    (r : Word (Generator v)) (hr : r ∈ (completedLaw v p).support) : r.length ≤ 4 := by
  rw [completedLaw_support] at hr
  rcases hr with ⟨w, hw, rfl⟩ | ⟨i, rfl⟩
  · simpa using hlen w hw
  · exact extraWord_length v i

/-- Assigning each named generator its specified vector, followed by
any group homomorphism, makes every positive-mass test exact. -/
theorem completedLaw_valid [Group G] (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ))
    (hvalid : ∀ r ∈ p.support, eval (fun g => Multiplicative.ofAdd (v g)) r = 1)
    (ρ : Multiplicative (Binary n) →* G)
    (r : Word (Generator v)) (hr : r ∈ (completedLaw v p).support) :
    eval (fun g => ρ (Multiplicative.ofAdd (generatorLabel v g))) r = 1 := by
  have htrue : eval (fun g => Multiplicative.ofAdd (generatorLabel v g)) r = 1 := by
    rw [completedLaw_support] at hr
    rcases hr with ⟨w, hw, rfl⟩ | ⟨i, rfl⟩
    · rw [eval_liftWord]
      exact hvalid w hw
    · exact extraWord_trivial v i
  rw [← freeWord_eval] at htrue ⊢
  let P : FreeGroup (Generator v) →* G :=
    ρ.comp (FreeGroup.lift (fun g => Multiplicative.ofAdd (generatorLabel v g)))
  have he : FreeGroup.lift (fun g => ρ (Multiplicative.ofAdd (generatorLabel v g))) = P := by
    apply MonoidHom.ext
    intro x
    exact (FreeGroup.lift_unique P (fun _ => by simp [P]) (x := x)).symm
  rw [he, show P (freeWord r) = ρ _ from rfl, htrue, map_one]

/-- Every positive-probability emitted word is included in the group
presentation; no zero-mass Fourier occurrence is needed. -/
theorem completedLaw_identification (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ))
    (hvalid : ∀ r ∈ p.support, eval (fun g => Multiplicative.ofAdd (v g)) r = 1) :
    ∃ e : PresentedGroup (freeWord '' (completedLaw v p).support) ≃* Multiplicative (Binary n),
      ∀ s, e (PresentedGroup.of s) = Multiplicative.ofAdd (generatorLabel v s) := by
  have hsupport : (completedLaw v p).support =
      Set.range (word v (fun r : p.support => r.val)) := by
    ext r
    rw [completedLaw_support]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl ⟨w, hw⟩, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
    · rintro ⟨s, rfl⟩
      cases s with
      | inl i => exact Or.inl ⟨i.val, i.property, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
  have hrel : freeWord '' (completedLaw v p).support =
      relators v (fun r : p.support => r.val) := by
    rw [hsupport]
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, rfl⟩
  rw [hrel]
  exact presentedGroup_identification v (fun r : p.support => r.val) (fun r => hvalid r r.property)

/-- The final set of relators fits inside one occurrence for each
Fourier draw and for each extra row. Zero mass and repeated words
can only decrease the support cardinality. -/
theorem completedLaw_support_size {S : Type} [Fintype S] (v : Γ → Binary n)
    [Nonempty (ExtraIndex v)] (φ : PMF S) (f : S → Word Γ) :
    ∃ K : Finset (Word (Generator v)), (completedLaw v (φ.map f)).support ⊆ K ∧
      K.card ≤ Fintype.card S + n + n * n + Fintype.card Γ * (n + 2) := by
  classical
  let K := Finset.univ.image (word v f)
  refine ⟨K, ?_, ?_⟩
  · intro r hr
    rw [completedLaw_support] at hr
    rcases hr with ⟨w, hw, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      exact Finset.mem_image_of_mem (word v f) (Finset.mem_univ (Sum.inl s))
    · exact Finset.mem_image_of_mem (word v f) (Finset.mem_univ (Sum.inr i))
  · have h : K.card ≤ Fintype.card S + Fintype.card (ExtraIndex v) := by
      simpa [K] using
        (Finset.card_image_le (f := word v f) (s := Finset.univ))
    have h' := card_extraIndex_le v
    omega

/-- If the finite Fourier draw law has rational masses, so does
the complete law on the actual named words. -/
theorem completedLaw_rational {S : Type} [Finite S] (v : Γ → Binary n)
    [Nonempty (ExtraIndex v)] (φ : PMF S) (f : S → Word Γ)
    (hφ : CVY.Weighted.HasRationalMass φ) :
    CVY.Weighted.HasRationalMass (completedLaw v (φ.map f)) := by
  unfold completedLaw
  apply CVY.Weighted.hasRationalMass_bind (CVY.Weighted.hasRationalMass_uniform _)
  intro b
  cases b
  · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
    exact CVY.Weighted.hasRationalMass_map _ hφ
  · simp only [ite_true]
    exact CVY.Weighted.hasRationalMass_map _ (CVY.Weighted.hasRationalMass_uniform _)

end Law

section Expectation

variable {S T : Type}

def realExpect (p : PMF S) (c : S → ℝ) : ℝ := ∑' s, (p s).toReal * c s

theorem realExpect_eq_sum_of_support (p : PMF S) (c : S → ℝ) (s : Finset S)
    (hs : p.support ⊆ s) : realExpect p c = ∑ x ∈ s, (p x).toReal * c x := by
  unfold realExpect
  apply tsum_eq_sum
  intro x hx
  have h : p x = 0 := by simpa [PMF.mem_support_iff] using mt (@hs x) hx
  simp [h]

theorem realExpect_map_finite [Fintype S] (p : PMF S) (f : S → T) (c : T → ℝ) :
    realExpect (p.map f) c = ∑ s, (p s).toReal * c (f s) := by
  classical
  let K : Finset T := Finset.univ.image f
  have hsupport : (p.map f).support ⊆ K := by
    intro r hr
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
  rw [realExpect_eq_sum_of_support _ _ K hsupport]
  have h (r : T) : ((p.map f) r).toReal * c r =
      ∑ s, if r = f s then (p s).toReal * c (f s) else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum, Finset.sum_mul]
    · apply Finset.sum_congr rfl
      intro s _
      split_ifs with h
      · rw [h]
      · simp
    · intro s _
      split <;> simp [PMF.apply_ne_top]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (f s)]
  · simp
  · intro r _ hr
    simp [hr]
  · intro hs
    exact False.elim (hs (Finset.mem_image_of_mem _ (Finset.mem_univ s)))

variable [Fintype Γ]

theorem completedLaw_mass_lower (v : Γ → Binary n) [Nonempty (ExtraIndex v)]
    (p : PMF (Word Γ)) (r : Word (Generator v)) :
    ((p.map (liftWord v)) r).toReal ≤ 2 * (completedLaw v p r).toReal := by
  have hm : (2 : ENNReal)⁻¹ * (p.map (liftWord v)) r ≤ completedLaw v p r := by
    rw [completedLaw_apply]
    exact le_self_add
  have hh := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hm
  rw [ENNReal.toReal_mul] at hh
  have hhalf : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
  rw [hhalf] at hh
  linarith

/-- On any nonnegative word cost, the original Fourier expectation
is at most twice the completed presentation's expectation. -/
theorem completedLaw_expect_bound [Fintype S] (v : Γ → Binary n)
    [Nonempty (ExtraIndex v)] (φ : PMF S) (f : S → Word Γ)
    (c : Word (Generator v) → ℝ) (hc : ∀ r, 0 ≤ c r) :
    (∑ s, (φ s).toReal * c (liftWord v (f s))) ≤ 2 * realExpect (completedLaw v (φ.map f)) c := by
  classical
  let p := φ.map f
  let q := completedLaw v p
  have hp : p.support.Finite := by
    rw [PMF.support_map]
    exact (Set.toFinite _).image _
  let K := (completedLaw_support_finite v p hp).toFinset
  have hq : q.support ⊆ K := by simp [q, K]
  have hm : (p.map (liftWord v)).support ⊆ K := by
    rw [PMF.support_map]
    intro r hr
    apply hq
    change r ∈ (completedLaw v p).support
    rw [completedLaw_support]
    exact Or.inl hr
  have hl : (∑ s, (φ s).toReal * c (liftWord v (f s))) =
      realExpect (p.map (liftWord v)) c := by
    change _ = realExpect ((φ.map f).map (liftWord v)) c
    rw [PMF.map_comp]
    exact (realExpect_map_finite φ (liftWord v ∘ f) c).symm
  rw [hl, realExpect_eq_sum_of_support _ _ _ hm, realExpect_eq_sum_of_support _ _ _ hq,
    Finset.mul_sum]
  exact Finset.sum_le_sum (fun r _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (completedLaw_mass_lower v p r) (hc r))

end Expectation

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeNamedPresentation
