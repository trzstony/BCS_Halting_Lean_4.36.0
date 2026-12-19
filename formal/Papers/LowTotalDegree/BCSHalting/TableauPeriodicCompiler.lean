module

public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicCrop
public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicFill

/-! End - to - end machine - to - periodic - Wang compiler. Soundness crops an
accepting rectangle; completeness tiles a periodic square with a padded
accepting history and a finite crop from the Robinson plane. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauPeriodicCompiler

open Turing TableauTM0 TableauPeriodicRules TableauPeriodicFill TableauPeriodicCrop
open Cslib.WangTile.Robinson (IndexPlane)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  {M : TM0.Machine Γ Λ} {input : List Γ}

omit [DecidableEq Γ] [DecidableEq Λ] in
theorem padded_square (h : (TM0.eval M input).Dom) :
    ∃ (L o : ℤ) (rows : ℕ → ℤ → Cell Γ Λ), 2 ≤ L ∧
      LegalRectangle M input o 1 (L - 1) (L - 2).toNat rows ∧ (input.length : ℤ) ≤ L - o := by
  obtain ⟨n, hhalt⟩ := (terminal_iterate_iff_dom M input).2 h
  let L : ℤ := 2 * (n : ℤ) + input.length + 3
  let o : ℤ := n + 1
  have hL : 2 ≤ L := by dsimp [L]; omega
  obtain ⟨rows, R⟩ := padded_rectangles M input o 1 (L - 1) n (L - 2).toNat hhalt
    (by dsimp [L]; omega) (by dsimp [o]; omega) (by dsimp [L, o]; omega)
  exact ⟨L, o, rows, hL, R, by dsimp [L, o]; omega⟩

theorem has_indexPlane : Nonempty IndexPlane := by
  obtain ⟨f, hf⟩ := Cslib.WangTile.Robinson.tilesPlane_tileSet
  obtain ⟨P, _⟩ := Cslib.WangTile.Robinson.exists_plane_eq hf
  exact ⟨P⟩

theorem periodic_of_halts (h : (TM0.eval M input).Dom) : AxisPeriodic M input := by
  obtain ⟨L, o, rows, hL, R, hfit⟩ := padded_square h
  obtain ⟨P⟩ := has_indexPlane
  obtain ⟨phase, hvalid⟩ := fill_valid L hL P R hfit
  have he : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
  have hp : 0 < L.toNat := by omega
  refine ⟨fill L P rows phase, L.toNat, L.toNat, hp, hp, ?_, ?_, hvalid⟩
  · intro x y
    rw [he]
    exact fill_period_x L P rows phase x y
  · intro x y
    rw [he]
    exact fill_period_y L P rows phase x y

theorem axis_periodic_iff_halts (M : TM0.Machine Γ Λ) (input : List Γ) :
    AxisPeriodic M input ↔ (TM0.eval M input).Dom :=
  ⟨halts_of_periodic, periodic_of_halts⟩

variable [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- The local compiler is an actual finite list computation. Periodic
tiling is equivalent to halting on the supplied machine and input. -/
theorem compile_periodic_iff_halts (M : TM0.Machine Γ Λ) (input : List Γ) :
    Wang.HasDoublyPeriodicTiling (compile M input) ↔ (TM0.eval M input).Dom :=
  (compile_iff M input).trans (axis_periodic_iff_halts M input)

/-- The exact statement used by the finite torus and finite - ring
constructions in the next manuscript section. -/
theorem compile_torus_iff_halts (M : TM0.Machine Γ Λ) (input : List Γ) :
    (∃ m n : ℕ, Wang.torusTileableBool (compile M input) m n = true) ↔
      (TM0.eval M input).Dom :=
  (Wang.doubly_periodic_iff_finite_torus _).symm.trans (compile_periodic_iff_halts M input)

end Papers.LowTotalDegree.BCSHalting.TableauPeriodicCompiler
