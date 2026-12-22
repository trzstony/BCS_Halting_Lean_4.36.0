module

public import Papers.LowTotalDegree.BCSHalting.ManuscriptStructureSemidirect
import Mathlib.Tactic

/-! The actual semidirect multiplication and its prescribed action on
the upper rectangular and central blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ManuscriptStructureSemidirectAction

open Matrix MatrixMachineWitness MatrixMachineSubgroups MatrixGroupGeneration
open MatrixBlockTransport MatrixBlockDecomposition MatrixBlockFactorEntries
open PrecisionConjugationTests ManuscriptStructureSemidirect

/-- The manuscript action fixes the complementary diagonal and final
column there, while left-multiplying the two upper blocks B and c. -/
theorem top_conjugates_blocks (n : ℕ) (U : (Matrix (Fin (n + 3)) (Fin (n + 3)) A)ˣ)
    (L : (Matrix (Fin 4) (Fin 4) A)ˣ) (v : Matrix (Fin 4) Unit A)
    (B : Matrix (Fin (n + 3)) (Fin 4) A) (c : Matrix (Fin (n + 3)) Unit A) :
    topEmbed n U * inMachine n (hBlock L v B c) * (topEmbed n U)⁻¹ =
      inMachine n (hBlock L v (U.val * B) (U.val * c)) := by
  simp only [topEmbed, MonoidHom.comp_apply, ← map_inv, ← map_mul]
  congr 1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hBlock_val, hBlock_val]
  change fromBlocks U.val 0 0 1 * fromBlocks 1 (cols B c) 0 _ *
    fromBlocks U⁻¹.val 0 0 1 = _
  have he : U.val * U⁻¹.val = 1 := Units.val_mul U U⁻¹ ▸ congrArg Units.val (mul_inv_cancel U)
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero,
    zero_add, Matrix.one_mul, he]
  congr 1
  ext i j
  cases j <;> rfl

def action (n : ℕ) (p : pGenerated n) (h : hGenerated n) : hGenerated n :=
  ⟨p.val * h.val * p.val⁻¹, p_conjugates_h n p.property h.property⟩

def factorsToFull (n : ℕ) (h : hGenerated n) (p : pGenerated n) : Full n :=
  ⟨h.val * p.val, by
    rw [full_eq_sup]
    exact (hGenerated n ⊔ pGenerated n).mul_mem
      ((le_sup_left : hGenerated n ≤ hGenerated n ⊔ pGenerated n) h.property)
      ((le_sup_right : pGenerated n ≤ hGenerated n ⊔ pGenerated n) p.property)⟩

theorem factorsToFull_bijective (n : ℕ) :
    Function.Bijective (fun x : hGenerated n × pGenerated n => factorsToFull n x.1 x.2) := by
  constructor
  · intro a b e
    have he := congrArg Subtype.val e
    change a.1.val * a.2.val = b.1.val * b.2.val at he
    obtain ⟨h, p⟩ := full_factor_unique n he
    exact Prod.ext h p
  · intro g
    obtain ⟨h, p, e⟩ := full_factor n g
    exact ⟨(h, p), Subtype.ext e⟩

/-- The generated G uses precisely the H ⋊ P multiplication convention. -/
theorem factorsToFull_mul (n : ℕ) (h h' : hGenerated n) (p p' : pGenerated n) :
    factorsToFull n h p * factorsToFull n h' p' =
      factorsToFull n (h * action n p h') (p * p') := by
  apply Subtype.ext
  change (h.val * p.val) * (h'.val * p'.val) =
    (h.val * (p.val * h'.val * p.val⁻¹)) * (p.val * p'.val)
  group

end Papers.LowTotalDegree.BCSHalting.ManuscriptStructureSemidirectAction
