module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBlockMixture

/-! The ordered pair and uniform slot implementation of punctured BLR. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign

open RecoveryTripleDesign Cslib.Quantum Finset
open scoped ComplexOrder

variable {F I n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Fintype I]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

open Classical in
abbrev OrderedPair (I F : Type) [Zero F] :=
  {p : Point I F × Point I F // p.1 ≠ p.2}

def entry (p : OrderedPair I F) (i : Fin 3) : Point I F :=
  if i = 0 then p.val.1 else if i = 1 then p.val.2
  else sumPoint p.val.1 p.val.2 p.property

open Classical in
omit [Fintype F] [Fintype I] in
theorem sum_slot (p : OrderedPair I F) (f : Point I F → ℝ) :
    (∑ x ∈ block p.val.1 p.val.2, f x) = ∑ i : Fin 3, f (entry p i) := by
  have ha : p.val.1 ≠ sumPoint p.val.1 p.val.2 p.property := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val.1.val = p.val.1.val + p.val.2.val at hh
    exact p.val.2.property (add_left_cancel (show p.val.1.val + p.val.2.val =
      p.val.1.val + 0 by simpa using hh.symm))
  have hb : p.val.2 ≠ sumPoint p.val.1 p.val.2 p.property := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val.2.val = p.val.1.val + p.val.2.val at hh
    exact p.val.1.property (add_right_cancel (show p.val.1.val + p.val.2.val =
      0 + p.val.2.val by simpa using hh.symm))
  rw [block_of_ne p.property, sum_insert (by simp [p.property, ha]),
    sum_insert (by simp [hb]), sum_singleton, Fin.sum_univ_three]
  rw [← add_assoc]
  rfl

open Classical in
noncomputable def extendPOVM [Fintype (Point I F → ZMod 2)]
    [DecidableEq (Point I F → ZMod 2)] (M : OrderedPair I F → POVM (Point I F → ZMod 2) n)
    (j : Point I F × Point I F) : POVM (Point I F → ZMod 2) n :=
  if h : j.1 ≠ j.2 then M ⟨j, h⟩ else POVM.const 0

open Classical in
theorem ordered_loss (hn : 2 < Fintype.card (I → F))
    (ρ : Matrix (n × m) (n × m) ℂ)
    (M : OrderedPair I F → POVM (Point I F → ZMod 2) n) (N : Point I F → POVM (ZMod 2) m) :
    MixedBlock.loss ρ design.mass (conditioned design (extendPOVM M) 0) N =
      (∑ p : OrderedPair I F, (∑ i : Fin 3,
        MixedBlock.prob ρ (M p) (N (entry p i)) (fun f b => f (entry p i) ≠ b)) / 3) /
        Design.denom (Point I F) := by
  have hn' : 2 ≤ Fintype.card (Point I F) := by rw [point_card]; omega
  rw [conditioned_loss design hn']
  congr 1
  let emb : OrderedPair I F ↪ Point I F × Point I F := ⟨Subtype.val, Subtype.val_injective⟩
  have he : Design.pairs (Point I F) = univ.map emb := by
    ext j
    rw [mem_map]
    constructor
    · intro hj
      exact ⟨⟨j, (mem_offDiag.mp hj).2.2⟩, mem_univ _, rfl⟩
    · rintro ⟨p, _, rfl⟩
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, p.property⟩
  rw [he, sum_map]
  apply sum_congr rfl
  intro p _
  change (∑ x ∈ block p.val.1 p.val.2, MixedBlock.prob ρ (extendPOVM M p.val) (N x)
    (fun f b => f x ≠ b)) / (block p.val.1 p.val.2).card = _
  rw [show (block p.val.1 p.val.2).card = 3 from design.card _ _ p.property, sum_slot]
  simp [extendPOVM, p.property]


open Classical in
theorem ordered_bounds (hn : 2 < Fintype.card (I → F))
    {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : OrderedPair I F → POVM (Point I F → ZMod 2) n) (B : Point I F → POVM (ZMod 2) m)
    (hM : ∀ p g, ¬ even (block p.val.1 p.val.2) g → (M p).effect g = 0) :
    ∃ P : POVM (Point I F → ZMod 2) n,
      EndToEnd.IsProjPOVM P ∧ (∀ w ∉ traceCode, P.effect w = 0) ∧
      (∑ x, MixedBlock.prob ρ P (B x) (fun w b => w x ≠ b) / Fintype.card (Point I F)) ≤
      sharpBlockConstant 3 *
        ((∑ p : OrderedPair I F,
          (∑ i : Fin 3, MixedBlock.prob ρ (M p) (B (entry p i))
            (fun f b => f (entry p i) ≠ b)) / 3) / Design.denom (Point I F)) := by
  let E := extendPOVM M
  have hm (j) (hj : j ∈ Design.pairs (Point I F)) (a)
      (ha : ¬ even (design.block j.1 j.2) a) : (E j).effect a = 0 := by
    have h : j.1 ≠ j.2 := (Finset.mem_offDiag.mp hj).2.2
    simp only [E, extendPOVM, dite_eq_left h]
    exact hM ⟨j, h⟩ a ha
  obtain ⟨P, _Q, hP, _, hs, _, hp, _, _⟩ :=
    punctured_block_decode hn hρ hρ1 (conditioned design E 0) B
      (conditioned_legal design E 0 even hm)
  have hloss := ordered_loss hn ρ M B
  exact ⟨P, hP, hs, hp.trans (le_of_eq (congrArg (sharpBlockConstant 3 * ·) hloss))⟩

end Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign
