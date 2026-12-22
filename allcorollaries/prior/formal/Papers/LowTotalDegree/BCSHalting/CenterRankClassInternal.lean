module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassAlgebra
public import Papers.LowTotalDegree.BCSHalting.CenterInternalBox
import Mathlib.Tactic

/-! If the relative commutant has a rank-class internal presentation,
its finite center twirling formula supplies the representatives
needed in the actual countersequence partition. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassInternal
open Matrix Finset Filter CenterSignRounding CenterBlockAtoms
open CenterAtomTransport CenterBlockRealTwirl CenterScalarTwirl CenterRankClassAlgebra
open CenterBoundedTwirl TracialInternalHermitian TracialMatrixQuotient
open CenterSpectralContraction TracialCenterSpectralCovariance CenterInternalBox
open scoped BigOperators

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
variable (l : Filter ℕ) (C : Subring (RingQuotient dim l))

def A (i : ℕ) : Atoms (J i) (Fin (dim i)) := mapAtoms (T i) (atoms (n i) (r i))

def V (i : ℕ) (s : ∀ j, Choice (n i j)) : unitary (M dim i) := U (n i) (r i) (T i) s

def HasInternalRankModel : Prop :=
  ∀ x, x ∈ C ↔ ∃ Y : BSeq dim,
    (∀ i, Y.val i ∈ rankAlgebra (n i) (r i) (T i)) ∧ q dim l Y = x

omit [∀ i j, NeZero (n i j)] in
theorem form_central (hC : HasInternalRankModel dim n r T l C)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) :
    ∃ hc : q dim l (ofCoefficients dim (A dim n r T) f hf) ∈ C,
      (⟨_, hc⟩ : C) ∈ Subring.center C :=
  center_box_of_internal dim l (A dim n r T) (fun i => rankAlgebra (n i) (r i) (T i)) C hC
    (fun i => atoms_mem (n i) (r i) (T i))
    (fun i => atoms_central (n i) (r i) (T i)) f hf

theorem unit_mem_internal (hC : HasInternalRankModel dim n r T l C)
    (s : ∀ i j, Choice (n i j)) :
    q dim l (unitaryMatrix dim (fun i => V dim n r T i (s i))) ∈ C := by
  apply (hC _).2
  exact ⟨unitaryMatrix dim (fun i => V dim n r T i (s i)),
    fun i => unit_mem (n i) (r i) (T i) (s i), rfl⟩

theorem twirl_from_internal (hC : HasInternalRankModel dim n r T l C)
    (x : RingQuotient dim l) (hx : x ∈ C) (hxStar : star x = x) :
    ∃ (Y Z : BSeq dim) (f : ∀ i, J i → ℝ), q dim l Y = x ∧
      (∀ i, Z.val i = form (A dim n r T i) (f i)) ∧
      ∀ i, Z.val i = ((Fintype.card (∀ j, Choice (n i j)) : ℝ)⁻¹) •
        ∑ s, conjugate (V dim n r T i s) (Y.val i) := by
  obtain ⟨Y, hY, hH, hq⟩ := exists_internal_hermitian dim l
    (fun i => rankAlgebra (n i) (r i) (T i))
    (fun i => rankAlgebra_star (n i) (r i) (T i)) hxStar ((hC x).1 hx)
  have hc (i : ℕ) : ∃ f : J i → ℝ,
      (twirl dim (V dim n r T) Y).val i = form (A dim n r T i) f := by
    obtain ⟨X, hX⟩ := (in_rankAlgebra (n i) (r i) (T i) _).1 (hY i)
    have hHerm : (transported (n i) (r i) (T i) X).IsHermitian := hX ▸ hH i
    obtain ⟨f, hf⟩ := block_twirl_real_of_transport (n i) (r i) (T i) X hHerm
    refine ⟨f, ?_⟩
    rw [show (twirl dim (V dim n r T) Y).val i =
      ((Fintype.card (∀ j, Choice (n i j)) : ℝ)⁻¹) •
        ∑ s, conjugate (V dim n r T i s) (Y.val i) from rfl, ← hX]
    exact hf
  choose f hf using hc
  exact ⟨Y, twirl dim (V dim n r T) Y, f, hq, hf, fun _ => rfl⟩

end Papers.LowTotalDegree.BCSHalting.CenterRankClassInternal
