/-
Portions adapted from CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal.
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the CslibFrontier LICENSE.
-/

import BinaryUniversalPrefix

/-! The same pinned universal TM construction, with the two projections of
the paired program and input supplied to the partial-recursive interpreter.
This avoids specializing the program with a numeral in unary. -/

namespace HaltingLCS.PairedUniversalSource

open Relation Turing StateTransition ToPartrec PartrecToTM2

theorem exists_univ : ∃ u : Code, ∀ n : ℕ,
    (u.eval [n]).Dom ↔ ((Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2).Dom := by
  have hf : Partrec fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2 :=
    Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  obtain ⟨u, hu⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  refine ⟨u, fun n => ?_⟩
  have h : u.eval [n] = pure <$> (Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2 := hu ⟨[n], rfl⟩
  rw [h]
  rfl

/-- A `ToPartrec` code evaluating the program and input encoded in `n`. -/
noncomputable def univ : Code := Classical.choose exists_univ

theorem univ_spec (n : ℕ) :
    (univ.eval [n]).Dom ↔ ((Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2).Dom :=
  Classical.choose_spec exists_univ n

/-- The labels of the `TM2` machine compiled from `univ`, with initial label the compiled
program. -/
def UΛ : Type := Λ'

noncomputable instance : Inhabited UΛ := ⟨trNormal univ Cont'.halt⟩

/-- The `TM2` machine compiled from `univ`. -/
def M₂ : UΛ → TM2.Stmt (fun _ : K' => Γ') UΛ (Option Γ') := tr

/-- The `TM1` machine simulating `M₂`. -/
noncomputable def M₁ := TM2to1.tr M₂

/-- The `TM0` machine simulating `M₁`. -/
noncomputable def M₀ := TM1to0.tr M₁

theorem supports₂ : TM2.Supports M₂ (codeSupp univ Cont'.halt : Finset UΛ) :=
  tr_supports univ Cont'.halt

/-- The finite set of `TM1` labels used by `M₁`. -/
noncomputable def S₁ := TM2to1.trSupp M₂ (codeSupp univ Cont'.halt : Finset UΛ)

theorem supports₁ : TM1.Supports M₁ S₁ := TM2to1.tr_supports M₂ supports₂

/-- The finite set of `TM0` states used by `M₀`. -/
noncomputable def S₀ := TM1to0.trStmts M₁ S₁

theorem supports₀ : TM0.Supports M₀ (S₀ : Set (TM1to0.Λ' M₁)) := TM1to0.tr_supports M₁ supports₁

noncomputable instance : Inhabited (S₀ : Set (TM1to0.Λ' M₁)) := ⟨⟨default, supports₀.1⟩⟩

/-- The restriction of `M₀` to its finitely many reachable states. -/
noncomputable def M₀' : TM0.Machine (TM2to1.Γ' K' fun _ => Γ') (S₀ : Set (TM1to0.Λ' M₁)) :=
  TM0.restrict M₀ supports₀

private theorem tm2_init_eq (v : List ℕ) :
    (TM2.init K'.main (trList v) : TM2.Cfg (fun _ : K' => Γ') UΛ (Option Γ')) =
      PartrecToTM2.init univ v := by
  simp only [TM2.init, PartrecToTM2.init]
  congr 1 with k : 1
  cases k <;> rfl

private theorem dom_M₂ (n : ℕ) :
    (TM2.eval M₂ K'.main (trList [n])).Dom ↔ (univ.eval [n]).Dom := by
  rw [TM2.eval, Part.map_Dom, tm2_init_eq]
  have := tr_eval univ [n]
  change StateTransition.eval (TM2.step M₂) _ = _ at this
  rw [this]
  rfl

theorem halts_iff_index (n : ℕ) :
    (TM0.eval M₀' (TM0.Universal.input n)).Dom ↔
      ((Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2).Dom := by
  rw [TM0.Universal.input, M₀', TM0.eval_restrict_dom M₀ supports₀,
    M₀, TM1to0.tr_eval, M₁, TM2to1.tr_eval_dom, dom_M₂, univ_spec]

end HaltingLCS.PairedUniversalSource

namespace HaltingLCS.BinaryPairedPrefix

open Turing Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.BinaryUniversalPrefix HaltingLCS.NativeRelatorSyntax HaltingLCS.NativeEncodedModel
open HaltingLCS.NativeWindowEnumeration (binaryPair)
open HaltingLCS.PairedUniversalSource (M₀' S₀ M₁ halts_iff_index)

noncomputable abbrev States := (S₀ : Set (TM1to0.Λ' M₁))

noncomputable def compilePair {nq ns : ℕ} (eq : States ≃ Fin nq) (es : Tape ≃ Fin ns)
    (p : ℕ × ℕ) : Output :=
  NativeTilingPrefix.run M₀' eq es (tapeCode es (Nat.pair p.1 p.2))

theorem compilePair_polytime {nq ns : ℕ} (eq : States ≃ Fin nq) (es : Tape ≃ Fin ns) :
    ComputableInPolyTime (compilePair eq es) (encPair encNat encNat) encOutput := by
  exact (NativeTilingPrefix.run_polytime M₀' eq es).comp
    ((tapeCode_polytime es).comp (binaryPair (fst _ _) (snd _ _)))

theorem compilePair_iff {nq ns : ℕ} (eq : States ≃ Fin nq) (es : Tape ≃ Fin ns) (p : ℕ × ℕ) :
    ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom ↔
      HasFiniteModel (compilePair eq es p) := by
  classical
  rw [compilePair, tapeCode_exact]
  exact ((halts_iff_index (Nat.pair p.1 p.2)).trans (by rw [Nat.unpair_pair])).symm.trans
    (halts_iff_encoded_model M₀' eq es _)

theorem binary_paired_halting_prefix :
    ∃ f : ℕ × ℕ → Output, ComputableInPolyTime f (encPair encNat encNat) encOutput ∧
      ∀ p, ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom ↔ HasFiniteModel (f p) := by
  classical
  let eq := Fintype.equivFin States
  let es := Fintype.equivFin Tape
  exact ⟨compilePair eq es, compilePair_polytime eq es, compilePair_iff eq es⟩

end HaltingLCS.BinaryPairedPrefix

#print axioms HaltingLCS.PairedUniversalSource.halts_iff_index
#print axioms HaltingLCS.BinaryPairedPrefix.compilePair_polytime
#print axioms HaltingLCS.BinaryPairedPrefix.binary_paired_halting_prefix
