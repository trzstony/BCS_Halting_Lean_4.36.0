module

public import Papers.LowTotalDegree.BCSHalting.RecoveryTripleRobustness
public import Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedFourier
import Mathlib.Tactic

/-! The concrete punctured binary additive space as a triple design. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign

open Finset RecoveryPuncturedTriples RecoveryPuncturedFourier RecoveryTripleDesign TraceCharacter

variable {F I : Type} [Field F] [Algebra (ZMod 2) F]

abbrev Point (I F : Type) [Zero F] := {x : I → F // x ≠ 0}

theorem add_ne_zero_of_ne (a b : Point I F) (h : a ≠ b) :
    a.val + b.val ≠ 0 := by
  intro hh
  apply h
  exact Subtype.ext (add_right_cancel (hh.trans (mask_add_self b.val).symm))

def sumPoint (a b : Point I F) (h : a ≠ b) : Point I F :=
  ⟨a.val + b.val, add_ne_zero_of_ne a b h⟩

open Classical in
noncomputable def block (a b : Point I F) : Finset (Point I F) :=
  if h : a ≠ b then {a, b, sumPoint a b h} else ∅

open Classical in
theorem block_of_ne {a b : Point I F} (h : a ≠ b) :
    block a b = {a, b, sumPoint a b h} := by simp [block, h]

def forget : Point I F ↪ (I → F) :=
  ⟨Subtype.val, Subtype.val_injective⟩

open Classical in
theorem map_block {a b : Point I F} (h : a ≠ b) :
    (block a b).map forget = triple a.val b.val := by
  rw [block_of_ne h]
  simp [forget, sumPoint, triple]

open Classical in
noncomputable def design : Design (Point I F) where
  block := block
  card a b h := by
    rw [← card_map (f := forget), map_block h]
    exact card_triple a.property b.property (fun he => h (Subtype.ext he))
  first_mem a b h := by rw [block_of_ne h]; simp
  second_mem a b h := by rw [block_of_ne h]; simp
  unique a b hab x y hxy hx hy := by
    apply map_injective forget
    rw [map_block hxy, map_block hab]
    have hx' : x.val ∈ triple a.val b.val := by
      rw [← map_block hab]
      exact mem_map_of_mem forget hx
    have hy' : y.val ∈ triple a.val b.val := by
      rw [← map_block hab]
      exact mem_map_of_mem forget hy
    exact triple_pair_unique mask_add_self hx' hy' (fun he => hxy (Subtype.ext he))

variable [Fintype F] [Fintype I]

open Classical in
omit [Algebra (ZMod 2) F] in
theorem map_points : (univ : Finset (Point I F)).map forget =
    nonzeroMasks (F := F) (I := I) := by
  ext x
  simp only [mem_map, mem_univ, true_and, nonzeroMasks, mem_erase]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.property, trivial⟩
  · intro hx
    exact ⟨⟨x, hx.1⟩, rfl⟩

open Classical in
omit [Algebra (ZMod 2) F] in
theorem point_card :
    Fintype.card (Point I F) = Fintype.card (I → F) - 1 := by
  rw [← card_nonzeroMasks, ← map_points, card_map, card_univ]


open Classical in
omit [Algebra (ZMod 2) F] in
theorem map_pairs : (Design.pairs (Point I F)).map (forget.prodMap forget) =
    (nonzeroMasks (F := F) (I := I)).offDiag := by
  ext ⟨x, y⟩
  rw [mem_map, mem_offDiag]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    change (a.val, b.val) = (x, y) at he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    exact ⟨by simp [nonzeroMasks, a.property], by simp [nonzeroMasks, b.property],
      fun h => (mem_offDiag.mp hab).2.2 (Subtype.ext h)⟩
  · rintro ⟨hx, hy, hxy⟩
    have hx₀ : x ≠ 0 := (mem_erase.mp hx).1
    have hy₀ : y ≠ 0 := (mem_erase.mp hy).1
    refine ⟨(⟨x, hx₀⟩, ⟨y, hy₀⟩), mem_offDiag.mpr ?_, rfl⟩
    exact ⟨mem_univ _, mem_univ _, fun h => hxy (congrArg Subtype.val h)⟩

noncomputable def traceWord (a : I → F) (x : Point I F) : ZMod 2 :=
  Algebra.trace (ZMod 2) F (a ⬝ᵥ x.val)

open Classical in
noncomputable def traceCode : Finset (Point I F → ZMod 2) := univ.image traceWord

open Classical in
noncomputable def extend (f : Point I F → ZMod 2) (x : I → F) : ZMod 2 :=
  if h : x ≠ 0 then f ⟨x, h⟩ else 0

open Classical in
omit [Fintype F] [Fintype I] in
theorem even_block (f : Point I F → ZMod 2) {a b : Point I F} (hab : a ≠ b) :
    even (block a b) f ↔ f a + f b = f (sumPoint a b hab) := by
  rw [block_of_ne hab, even]
  have ha : a ≠ sumPoint a b hab := by
    intro h
    have h' := congrArg Subtype.val h
    change a.val = a.val + b.val at h'
    exact b.property (add_left_cancel (show a.val + b.val = a.val + 0 by simpa using h'.symm))
  have hb : b ≠ sumPoint a b hab := by
    intro h
    have h' := congrArg Subtype.val h
    change b.val = a.val + b.val at h'
    exact a.property (add_right_cancel (show a.val + b.val = 0 + b.val by simpa using h'.symm))
  rw [sum_insert (by simp [hab, ha]), sum_insert (by simp [hb]), sum_singleton]
  generalize f a = u, f b = v, f (sumPoint a b hab) = w
  decide +revert

open Classical in
omit [Fintype F] in
theorem traceWord_even (a : I → F) {x y : Point I F} (h : x ≠ y) :
    even (block x y) (traceWord a) := by
  rw [even_block _ h]
  simp [traceWord, sumPoint, dotProduct_add, map_add]


open Classical in
theorem classical_hyp (hn : 2 < Fintype.card (I → F)) :
    ExtendedBlock.Hyp (traceCode (I := I) (F := F)) even design.mass (1/2) 3 := by
  let NZ := nonzeroMasks (F := F) (I := I)
  have hn' : 2 ≤ Fintype.card (Point I F) := by rw [point_card]; omega
  apply block_hyp_of_oddRate design hn' traceCode
  · exact ⟨traceWord 0, mem_image_of_mem _ (mem_univ _)⟩
  · intro S hS f hf
    obtain ⟨a, b, hab, rfl⟩ := design.exists_pair_of_mass_ne_zero hS
    rcases mem_image.mp hf with ⟨u, _, rfl⟩
    exact traceWord_even u hab
  intro f
  have hzero : extend f 0 = 0 := by simp [extend]
  obtain ⟨a, ha⟩ := exists_punctured_approximation (extend f) hzero hn
  refine ⟨traceWord a, mem_image_of_mem _ (mem_univ _), ?_⟩
  let err (x : I → F) : ℝ := if Algebra.trace (ZMod 2) F (a ⬝ᵥ x) = extend f x then 0 else 1
  let reject (xy : (I → F) × (I → F)) : ℝ :=
    if extend f xy.1 + extend f xy.2 = extend f (xy.1 + xy.2) then 0 else 1
  have hnum : ((univ.filter fun x => traceWord a x ≠ f x).card : ℝ) = ∑ x ∈ NZ, err x := by
    rw [show NZ = univ.map forget by exact map_points.symm, sum_map, ← sum_boole]
    apply sum_congr rfl
    intro x _
    simp only [Function.Embedding.coeFn_mk, forget, err, extend, dite_eq_left x.property, traceWord]
    split <;> simp_all
  have hdenom : Design.denom (Point I F) = (NZ.offDiag.card : ℝ) := by
    rw [show NZ.offDiag = (Design.pairs (Point I F)).map (forget.prodMap forget) from
      map_pairs.symm, card_map, offDiag_card, card_univ]
    rw [Design.denom, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have hodd : oddRate design f = (∑ xy ∈ NZ.offDiag, reject xy) / (NZ.offDiag.card : ℝ) := by
    rw [oddRate, Design.sum_mass_mul, hdenom, ← map_pairs, sum_map]
    congr 1
    apply sum_congr rfl
    intro ⟨x, y⟩ hxy
    have h : x ≠ y := (mem_offDiag.mp hxy).2.2
    change (if even (block x y) f then (0 : ℝ) else 1) = reject _
    rw [even_block f h]
    change _ = reject (x.val, y.val)
    unfold reject
    have he : extend f (x.val + y.val) = f (sumPoint x y h) := by
      simp [extend, add_ne_zero_of_ne _ _ h, sumPoint]
    rw [he]
    simp [extend, x.property, y.property]
  have ho : 0 ≤ oddRate design f := by
    unfold oddRate
    exact sum_nonneg fun S _ => mul_nonneg (design.mass_nonneg hn' S) (by split <;> norm_num)
  have hhN : (2 : ℝ) < Fintype.card (I → F) := by exact_mod_cast hn
  have ht : ((Fintype.card (I → F) : ℝ) - 2) / Fintype.card (I → F) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  change (∑ x ∈ NZ, err x) / (NZ.card : ℝ) ≤
    ((Fintype.card (I → F) : ℝ) - 2) / Fintype.card (I → F) *
    ((∑ xy ∈ NZ.offDiag, reject xy) / (NZ.offDiag.card : ℝ)) at ha
  have hcard : NZ.card = Fintype.card (Point I F) := by
    change nonzeroMasks.card = Fintype.card (Point I F)
    rw [← map_points, card_map, card_univ]
  rw [← hnum, ← hodd, hcard] at ha
  exact ha.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht ho)

end Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign
