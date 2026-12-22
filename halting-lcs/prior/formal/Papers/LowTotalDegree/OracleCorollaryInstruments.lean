module

public import Papers.LowTotalDegree.OracleCorollaryReplay
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Sequential local instruments produce exactly the causal prefix effects
used by conditional transcript replay. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder

variable {I Msg R Coin K : Type} [Fintype I] [DecidableEq I] [Fintype R]

local notation "Mat" => Matrix I I ℂ

/-- An Alice instrument in Heisenberg form, using only the visible history
and the verifier's next message. -/
structure ResponseInstrument (Msg R I : Type) [Fintype I] [DecidableEq I] [Fintype R] where
  branch : History Msg R → Msg → R → Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ
  positive : ∀ h m a Y, 0 ≤ Y → 0 ≤ branch h m a Y
  complete : ∀ h m, (∑ a, branch h m a 1) = 1

/-- Arbitrary finite Kraus instruments give instances of the local model. -/
noncomputable def krausInstrument [Fintype K] (U : History Msg R → Msg → R → K → Mat)
    (hU : ∀ h m, (∑ a, ∑ j, (U h m a j)ᴴ * U h m a j) = 1) :
    ResponseInstrument Msg R I where
  branch h m a :=
    { toFun := fun Y => ∑ j, (U h m a j)ᴴ * Y * U h m a j
      map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
      map_smul' := fun c Y => by simp [smul_sum] }
  positive h m a Y hY := sum_nonneg fun j _ =>
    ((Matrix.nonneg_iff_posSemidef.mp hY).conjTranspose_mul_mul_same _).nonneg
  complete h m := by simpa only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one] using hU h m

def process (G : ResponseInstrument Msg R I) (h : History Msg R) :
    History Msg R × (Mat →ₗ[ℂ] Mat) :=
  h.foldl (fun q z => (q.1 ++ [z], q.2.comp (G.branch q.1 z.1 z.2))) ([], LinearMap.id)

private theorem process_history (G : ResponseInstrument Msg R I) (h : History Msg R) :
    (process G h).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h z ih =>
    unfold process at *
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]

private theorem process_snoc (G : ResponseInstrument Msg R I)
    (h : History Msg R) (m : Msg) (a : R) :
    (process G (h ++ [(m, a)])).2 = (process G h).2.comp (G.branch h m a) := by
  have history := process_history G h
  unfold process at *
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, history]

theorem process_positive (G : ResponseInstrument Msg R I) (h : History Msg R) :
    ∀ Y : Mat, 0 ≤ Y → 0 ≤ (process G h).2 Y := by
  induction h using List.reverseRecOn with
  | nil => exact fun _ hY => hY
  | append_singleton h z ih =>
    rcases z with ⟨m, a⟩
    intro Y hY
    rw [process_snoc]
    exact ih _ (G.positive h m a Y hY)

/-- The full previous local strategy contracts into causal prefix effects. -/
def instrumentPrefixes (G : ResponseInstrument Msg R I) : PrefixEffects Msg R I where
  effect h := (process G h).2 1
  nonneg h := process_positive G h _ zero_le_one
  empty := rfl
  complete h m := by
    simp_rw [process_snoc, LinearMap.comp_apply]
    rw [← map_sum, G.complete]

/-- Summing over all length-n transcripts of a causal instrument gives the
identity. The verifier's choice of message may depend on the same coins
and on every previous visible response. -/
theorem transcript_effects_sum (E : PrefixEffects Msg R I)
    (next : Coin → History Msg R → Msg) (c : Coin) (n : ℕ) :
    ∑ t : Fin n → R, E.effect (view next c (List.ofFn t)) = 1 := by
  classical
  induction n with
  | zero => simp [view, E.empty]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => R)), Fintype.sum_prod_type,
      sum_comm]
    simp only [Fin.snocEquiv_apply]
    have hl (a : R) (t : Fin n → R) :
        List.ofFn (Fin.snoc t a) = List.ofFn t ++ [a] := by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [hl, view_snoc, E.complete]
    exact ih

/-- The transcript measurement of the original interactive experiment. -/
noncomputable def transcriptPOVM (E : PrefixEffects Msg R I)
    (next : Coin → History Msg R → Msg) (c : Coin) (n : ℕ) : POVM (Fin n → R) I where
  effect t := E.effect (view next c (List.ofFn t))
  posSemidef t := (E.nonneg (view next c (List.ofFn t))).posSemidef
  sum_effect := transcript_effects_sum E next c n

end Papers.LowTotalDegree.OracleCorollary
