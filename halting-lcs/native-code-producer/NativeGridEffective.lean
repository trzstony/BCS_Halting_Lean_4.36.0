import NativeGridProgram

set_option autoImplicit false
set_option linter.unusedTactic false

namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes PrimitiveGaussianRecursion
open HaltingLCS.ExplicitCompiler Primrec

def gridEnv (n : ℕ) (l : List ℕ) : List RatCode :=
  l.map fun x => (x,0,n-1)

theorem gridEnv_rec : Primrec₂ gridEnv :=
  (list_map snd ((snd.pair ((const 0).pair (pred.comp (fst.comp fst)))).to₂)).to₂

def passAt (p : Program) (n : ℕ) (l : List ℕ) : Bool :=
  let c := execute (gridEnv n l) p
  ratNonneg (addCode c.2.2 (negCode (mulCode (n,0,0) c.1)))

theorem passAt_rec : Primrec₂ (fun (pn : Program × ℕ) (l : List ℕ) => passAt pn.1 pn.2 l) := by
  let A := (Program × ℕ) × List ℕ
  have hn : Primrec (fun a : A => a.1.2) := snd.comp fst
  have hp : Primrec (fun a : A => a.1.1) := fst.comp fst
  have hc := execute_rec.comp (gridEnv_rec.comp hn snd) hp
  exact (ratNonneg_rec.comp (addCode_rec.comp (snd.comp (snd.comp hc))
    (negCode_rec.comp (mulCode_rec.comp (hn.pair (const (0,0))) (fst.comp hc))))).to₂

def programPass (p : Program) (d n : ℕ) : Bool := gridTest (passAt p) d n

theorem programPass_rec : Primrec₂ (fun (pd : Program × ℕ) (n : ℕ) => programPass pd.1 pd.2 n) := by
  let P := (Program × ℕ) × ℕ
  have ht : Primrec (fun p : P => tuples (p.2+1) p.1.2) :=
    tuples_rec.comp (succ.comp snd) (snd.comp fst)
  have hm := list_map ht
    (passAt_rec.comp ((fst.comp (fst.comp fst)).pair (snd.comp fst)) snd).to₂
  exact ((list_foldl hm (const false)
    ((Primrec.or.comp (fst.comp snd) (snd.comp snd)).to₂)).of_eq fun p => by
      change _ = programPass p.1.1 p.1.2 p.2
      unfold programPass gridTest
      generalize tuples (p.2 + 1) p.1.2 = l
      have aux (c : Bool) : (l.map (passAt p.1.1 p.2)).foldl Bool.or c =
          (c || l.any (passAt p.1.1 p.2)) := by
        induction l generalizing c with
        | nil => simp
        | cons a l ih => simp [ih, Bool.or_assoc]
      simpa using aux false).to₂

theorem passAt_spec {d n : ℕ} (e : Expr d) (hn : 0 < n) (v : Fin d → Fin (n+1)) :
    passAt e.compile n (List.ofFn fun i => (v i).val) = true ↔
      e.rat (ratGrid v) ≤ e.lip / (n : ℚ) := by
  let env := gridEnv n (List.ofFn fun i => (v i).val)
  have hx (i : Fin d) : ratValue (env.getD i.val zeroCode) = ratGrid v i := by
    have hi : i.val < env.length := by simp [env,gridEnv]
    rw [List.getD_eq_getElem?_getD, getElem?_pos env i.val hi, Option.getD_some]
    have he : n - 1 + 1 = n := by omega
    simp [env,gridEnv,ratValue,denominator,ratGrid,he]
  have hs := e.compile_spec env
  simp_rw [hx] at hs
  have h₁ := congrArg Prod.fst hs
  have h₃ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.2) hs
  simp only [certVal] at h₁ h₃
  unfold passAt
  rw [ratNonneg_spec]
  change 0 ≤ ratValue (addCode (execute env e.compile).2.2
    (negCode (mulCode (n,0,0) (execute env e.compile).1))) ↔ _
  simp only [ratValue_add, ratValue_neg, ratValue_mul, h₁,h₃]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  simp [ratValue, denominator]
  constructor <;> intro h <;> nlinarith

theorem programPass_spec {d n : ℕ} (e : Expr d) (hn : 0 < n) :
    programPass e.compile d n = e.gridPass n := by
  apply Bool.eq_iff_iff.mpr
  rw [programPass, gridTest_iff, Expr.gridPass, decide_eq_true_eq]
  exact exists_congr fun v => passAt_spec e hn v

def Fails (pd : Program × ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ programPass pd.1 pd.2 n = false

theorem fails_re : REPred Fails := by
  let test (pd : Program × ℕ) (n : ℕ) : Bool := decide (0 < n) && !programPass pd.1 pd.2 n
  have hp : Primrec₂ test := (Primrec.and.comp
    ((nat_lt.comp (const 0) snd).decide) (Primrec.not.comp programPass_rec)).to₂
  refine (Partrec.rfind hp.to_comp.partrec.to₂).dom_re.of_eq fun pd => ?_
  refine (Nat.rfind_dom' (p := fun n => Part.some (test pd n))).trans ?_
  constructor
  · rintro ⟨j,hj,_⟩
    exact ⟨j, by simpa [test] using (Part.mem_some_iff.mp hj).symm⟩
  · rintro ⟨j,hj,hpass⟩
    exact ⟨j, Part.mem_some_iff.mpr (by simp [test,hj,hpass]), fun _ => trivial⟩

theorem infeasible_iff_compiled_fails {d : ℕ} (e : Expr d)
    (hnonneg : ∀ x ∈ cube d, 0 ≤ e.real x) :
    (¬ ∃ x ∈ cube d, e.real x = 0) ↔ Fails (e.compile,d) := by
  rw [e.infeasible_iff_failed_grid hnonneg]
  exact exists_congr fun n => and_congr_right fun hn => by rw [programPass_spec e hn]

end HaltingLCS.NativeGridFeasibility

#print axioms HaltingLCS.NativeGridFeasibility.fails_re
#print axioms HaltingLCS.NativeGridFeasibility.infeasible_iff_compiled_fails
