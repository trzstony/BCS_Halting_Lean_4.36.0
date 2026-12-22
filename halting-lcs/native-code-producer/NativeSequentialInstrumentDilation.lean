import Papers.LowTotalDegree.BCSHalting.VidickDilation

/-! A finite quantum instrument consists of Kraus operators K_a, with
sum K_a†K_a = I. A refinement may put environment and public message in
the same index A; an unused ancilla is retained as local memory. The
existing unitary-extension theorem extends the stacked isometry itself,
so this handles actual post-measurement state, not merely POVM statistics. -/
set_option autoImplicit false
namespace HaltingLCS.NativeSequentialInstrumentDilation

open Matrix
open scoped BigOperators Matrix Kronecker
open Papers.LowTotalDegree.BCSHalting.VidickDilation

variable {d A : Type*} [Fintype d] [DecidableEq d] [Fintype A] [DecidableEq A]

def stack (K : A → Matrix d d ℂ) : Matrix (d × A) d ℂ :=
  Matrix.of fun p j => K p.2 p.1 j

omit [DecidableEq A] in
theorem stack_isometry (K : A → Matrix d d ℂ)
    (h : ∑ a, (K a)ᴴ * K a = 1) : (stack K)ᴴ * stack K = 1 := by
  ext j k
  calc ((stack K)ᴴ * stack K) j k =
      ∑ i : d, ∑ a : A, star (K a i j) * K a i k := by
        simp [stack, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    _ = ∑ a : A, ((K a)ᴴ * K a) j k := by
      rw [Finset.sum_comm]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (1 : Matrix d d ℂ) j k := by rw [← Matrix.sum_apply, h]

theorem branch_stack (K : A → Matrix d d ℂ) (a : A) :
    ancillaProj d a * stack K = ancillaEmbed d a * K a := by
  classical
  ext p j
  rcases p with ⟨i,b⟩
  rw [ancillaProj, Matrix.diagonal_mul, Matrix.mul_apply]
  by_cases hb : b = a
  · subst b
    rw [Finset.sum_eq_single i]
    · simp [ancillaEmbed,stack]
    · intro k _ hki
      have hh : (i,a) ≠ (k,a) := fun h => hki (congrArg Prod.fst h).symm
      simp [ancillaEmbed,hh]
    · simp
  · have hh (k : d) : (i,b) ≠ (k,a) := fun h => hb (congrArg Prod.snd h)
    simp [ancillaEmbed,stack,hb,hh]

theorem instrument_unitary (K : A → Matrix d d ℂ)
    (h : ∑ a, (K a)ᴴ * K a = 1) (a₀ : A) :
    ∃ U : Matrix (d × A) (d × A) ℂ, U ∈ Matrix.unitaryGroup (d × A) ℂ ∧
      ∀ a, ancillaProj d a * (U * ancillaEmbed d a₀) =
        ancillaEmbed d a * K a := by
  obtain ⟨U,hU,hV⟩ := exists_unitary_extending a₀ (stack_isometry K h)
  exact ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU, fun a => by rw [hV,branch_stack]⟩

/-- The branch identity also holds at the vector level and keeps the
entire output state on the old memory and the chosen register slice. -/
theorem instrument_unitary_vec (K : A → Matrix d d ℂ)
    (h : ∑ a, (K a)ᴴ * K a = 1) (a₀ : A) :
    ∃ U : Matrix (d × A) (d × A) ℂ, U ∈ Matrix.unitaryGroup (d × A) ℂ ∧
      ∀ a (v : d → ℂ), ancillaProj d a *ᵥ (U *ᵥ (ancillaEmbed d a₀ *ᵥ v)) =
        ancillaEmbed d a *ᵥ (K a *ᵥ v) := by
  obtain ⟨U,hU,hb⟩ := instrument_unitary K h a₀
  exact ⟨U,hU,fun a v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hb, Matrix.mulVec_mulVec]⟩

theorem instrument_unitary_tensor {r : Type*} [Fintype r] [DecidableEq r]
    (K : A → Matrix d d ℂ) (h : ∑ a, (K a)ᴴ * K a = 1) (a₀ : A) :
    ∃ U : Matrix (d × A) (d × A) ℂ, U ∈ Matrix.unitaryGroup (d × A) ℂ ∧
      ∀ a, (ancillaProj d a ⊗ₖ (1 : Matrix r r ℂ)) *
          ((U ⊗ₖ (1 : Matrix r r ℂ)) * (ancillaEmbed d a₀ ⊗ₖ (1 : Matrix r r ℂ))) =
        (ancillaEmbed d a ⊗ₖ (1 : Matrix r r ℂ)) * (K a ⊗ₖ (1 : Matrix r r ℂ)) := by
  obtain ⟨U,hU,hb⟩ := instrument_unitary K h a₀
  refine ⟨U,hU,fun a => ?_⟩
  rw [← Matrix.mul_kronecker_mul, one_mul, ← Matrix.mul_kronecker_mul,
    one_mul, hb]
  simpa only [one_mul] using Matrix.mul_kronecker_mul (ancillaEmbed d a) (K a)
    (1 : Matrix r r ℂ) (1 : Matrix r r ℂ)

end HaltingLCS.NativeSequentialInstrumentDilation
#print axioms HaltingLCS.NativeSequentialInstrumentDilation.instrument_unitary
#print axioms HaltingLCS.NativeSequentialInstrumentDilation.instrument_unitary_vec

#print axioms HaltingLCS.NativeSequentialInstrumentDilation.instrument_unitary_tensor
