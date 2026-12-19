module

public import Papers.LowTotalDegree.TupleNativeMIPREInit
public import Papers.LowTotalDegree.TupleNativeMIPREReadPrepared
public import Papers.LowTotalDegree.TupleNativeMIPREImportedSim
import Mathlib.Tactic

/-! A generic native transducer for the published MIPRE evaluator. The input and output
are the actual preorder data encodings. A unary budget pays both the legacy evaluation
and a polynomial clock for its exact native simulation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE.TM.Interp MIPRE.Cost MIPRE.Cost.Machine

def nativeMIPREEvalSize (P : Prog) (p : List Bool × ℕ) : ℕ :=
  szBound (p.1.length + p.2) (1 + 2 * p.2) (esize P) p.2

def nativeMIPREEvalClock (P : Prog) (p : List Bool × ℕ) : ℕ :=
  let z := nativeMIPREEvalSize P p
  3 * p.2 * stepB z (3 * p.2 * z) + p.2 + 7

private theorem nativeMIPREEvalClock_polytime (P : Prog) :
    ComputableInPolyTime (nativeMIPREEvalClock P) (encPair encBits encUnary) encUnary := by
  let enc := encPair encBits encUnary
  have c (n : ℕ) : ComputableInPolyTime (fun _ : List Bool × ℕ => n) enc encUnary := .const n
  have r := ComputableInPolyTime.snd encBits encUnary
  have w := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)
  have v := w.unary_add' r
  have l := (c 1).unary_add' ((c 2).unary_mul' r)
  have lp := l.unary_mul' v
  have vp := v.unary_add' (c (esize P))
  have env := lp.unary_add' l
  have frame := (((vp.unary_add' lp).unary_add' l).unary_add' (c 4))
  have z := ((((vp.unary_add' (c 2)).unary_add' env).unary_add' (r.unary_mul' frame)
    ).unary_add' (c 1))
  have n := (c 3).unary_mul' r
  have b := (((c 100).unary_mul' ((z.unary_add' (n.unary_mul' z)).unary_add' (c 1))).unary_add' z
    ).unary_add' (c 30)
  exact (((n.unary_mul' b).unary_add' r).unary_add' (c 7)).of_enc_eq (fun _ => rfl)

noncomputable def nativeMIPREEval (P : Prog) (p : List Bool × ℕ) : Option (List Bool) :=
  nativeMIPREReadPrepared (nativeMIPREInitialPrepared P p,nativeMIPREEvalClock P p)

theorem nativeMIPREEval_polytime (P : Prog) :
    ComputableInPolyTime (nativeMIPREEval P) (encPair encBits encUnary) (encOption encBits) :=
  nativeMIPREReadPrepared_polytime.comp
    ((nativeMIPREInitialPrepared_polytime P).prod (nativeMIPREEvalClock_polytime P))

theorem nativeMIPREEval_exact {P : Prog} {v w : Data} {t r : ℕ}
    (hev : Eval [v] P w t) (ht : t ≤ r) :
    nativeMIPREEval P (v.toBits,r) = some w.toBits := by
  classical
  let m₀ : Machine.Cfg := ⟨.ev P,[v],[]⟩
  let V := v.toBits.length + r
  let Z := nativeMIPREEvalSize P (v.toBits,r)
  have hbase : CfgBound V 1 (esize P) 0 m₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w h
      simp [m₀] at h
    · intro p hp
      simp only [m₀, Ctrl.ev.injEq] at hp
      subst p
      exact le_rfl
    · simp [m₀]
    · intro w hw
      simp only [m₀, List.mem_singleton] at hw
      subst w
      change v.size ≤ v.toBits.length + r
      simp
    · simp [m₀]
    · intro f hf
      simp [m₀] at hf
  have htV : t ≤ V := ht.trans (Nat.le_add_left _ _)
  obtain ⟨N, e, hsteps, hN⟩ := eval_steps_count hev []
  obtain ⟨N', e', hsteps', hbnd⟩ := eval_steps_bound hev [] V 1 (esize P) 0 hbase htV
  have hex : ∃ i, IsFinal (Machine.step^[i] m₀) := ⟨N, hsteps.1 ▸ ⟨_, _, rfl⟩⟩
  obtain ⟨N₀, hfin, hmin, hN₀N, hN₀N'⟩ :
      ∃ N₀, IsFinal (Machine.step^[N₀] m₀) ∧
        (∀ i < N₀, ¬ IsFinal (Machine.step^[i] m₀)) ∧ N₀ ≤ N ∧ N₀ ≤ N' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi,
      Nat.find_min' hex (hsteps.1 ▸ ⟨_, _, rfl⟩), Nat.find_min' hex (hsteps'.1 ▸ ⟨_, _, rfl⟩)⟩
  obtain ⟨w₀, e₀, hfin'⟩ := hfin
  have hw₀ : w₀ = w := by
    have he := hsteps.1
    rw [show N = N₀ + (N - N₀) by omega, Nat.add_comm, Function.iterate_add_apply, hfin',
      step_final] at he
    exact Ctrl.ret.inj (Machine.Cfg.mk.inj he).1
  have hcost : costSum m₀ N₀ ≤ r := (costSum_mono m₀ hN₀N).trans (hsteps.2 ▸ ht)
  have hZ : ∀ i < N₀, sz (Machine.step^[i] m₀) ≤ Z := by
    intro i hi
    have h := hbnd i (by omega)
    exact sz_le (h.mono le_rfl (by omega) le_rfl (by omega))
  have hnf : ∀ i < N₀, ∀ a, (Machine.step^[i] m₀).ctrl = .ret a →
      (Machine.step^[i] m₀).kont ≠ [] := by
    intro i hi a ha hk
    exact hmin i hi ⟨a, (Machine.step^[i] m₀).env, by
      rcases hc : Machine.step^[i] m₀ with ⟨ctrl, env, kont⟩
      simp only [hc] at ha hk
      subst ha hk
      rfl⟩
  have hd := nativeMIPREInit_desc P (v.toBits,r)
  have hr := nativeMIPREInit_rep P v r
  obtain ⟨n, _, hn, c, ds, hreach, hd', hr', _⟩ :=
    sim_run Z N₀ m₀ _ _ r hd hr hZ hnf hcost
  rw [hfin', hw₀] at hr'
  obtain ⟨c', g, hf, hc⟩ := nativeMIPREFinalEntry hd' hr'
  have hN₀r : N₀ ≤ 3 * r := by omega
  have hX : (nativeMIPREInitDesc P (v.toBits,r) X).l.length = 0 := rfl
  rw [hX, Nat.zero_add] at hn
  have hnt : n ≤ 3 * r * stepB Z (3 * r * Z) :=
    hn.trans (Nat.mul_le_mul hN₀r (stepB_mono Z (Nat.mul_le_mul_right _ hN₀r)))
  have hsize : w.size ≤ r := hev.size_le.trans ht
  have htotal : n + (w.size + 7) ≤ nativeMIPREEvalClock P (v.toBits,r) := by
    change n + (w.size + 7) ≤ 3 * r * stepB Z (3 * r * Z) + r + 7
    omega
  exact nativeMIPREReadPrepared_exact (nativeMIPREInitialPrepared_represents P (v.toBits,r))
    htotal (hreach.trans hf).1 w g hc

end Papers.LowTotalDegree.Tuple
