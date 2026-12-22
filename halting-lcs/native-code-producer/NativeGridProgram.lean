import NativeGridEnumeration
import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion

set_option autoImplicit false
set_option linter.unusedTactic false

namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes PrimitiveGaussianRecursion
open Primrec

abbrev Cert := RatCode × RatCode × RatCode -- value, magnitude bound, Lipschitz bound
abbrev Instruction := ℕ × RatCode
abbrev Program := List Instruction

def absCode (x : RatCode) : RatCode := bif ratNonneg x then x else negCode x

theorem absCode_rec : Primrec absCode := Primrec.cond ratNonneg_rec Primrec.id negCode_rec

@[simp] theorem absCode_val (x : RatCode) : ratValue (absCode x) = |ratValue x| := by
  cases h : ratNonneg x
  · have hn : ratValue x < 0 := lt_of_not_ge fun hp => by
      have he := (ratNonneg_spec x).mpr hp
      simp [h] at he
    simp [absCode,h,abs_of_neg hn]
  · simp [absCode,h,abs_of_nonneg ((ratNonneg_spec x).mp h)]

def maxCode (x y : RatCode) : RatCode :=
  bif ratNonneg (addCode y (negCode x)) then y else x

theorem maxCode_rec : Primrec₂ maxCode :=
  (Primrec.cond (ratNonneg_rec.comp (addCode_rec.comp snd (negCode_rec.comp fst))) snd fst).to₂

@[simp] theorem maxCode_val (x y : RatCode) :
    ratValue (maxCode x y) = max (ratValue x) (ratValue y) := by
  have he : ratNonneg (addCode y (negCode x)) = true ↔ ratValue x ≤ ratValue y := by
    rw [ratNonneg_spec]; simp
  by_cases h : ratValue x ≤ ratValue y
  · simp [maxCode,he.mpr h,max_eq_right h]
  · have hn : ratNonneg (addCode y (negCode x)) = false :=
      Bool.eq_false_iff.mpr (h ∘ he.mp)
    simp [maxCode,hn,max_eq_left (le_of_not_ge h)]

def constantCert (x : RatCode) : Cert := (x,absCode x,zeroCode)
def variableCert (x : RatCode) : Cert := (x,oneCode,oneCode)
def addCert (x y : Cert) : Cert :=
  (addCode x.1 y.1, addCode x.2.1 y.2.1, addCode x.2.2 y.2.2)
def negCert (x : Cert) : Cert := (negCode x.1,x.2)
def mulCert (x y : Cert) : Cert :=
  (mulCode x.1 y.1, mulCode x.2.1 y.2.1,
    addCode (mulCode x.2.1 y.2.2) (mulCode y.2.1 x.2.2))
def absCert (x : Cert) : Cert := (absCode x.1,x.2)
def maxCert (x y : Cert) : Cert :=
  (maxCode x.1 y.1,addCode x.2.1 y.2.1,addCode x.2.2 y.2.2)

theorem constantCert_rec : Primrec constantCert := Primrec.id.pair (absCode_rec.pair (const _))
theorem variableCert_rec : Primrec variableCert := Primrec.id.pair (const _)
theorem negCert_rec : Primrec negCert := (negCode_rec.comp fst).pair snd
theorem absCert_rec : Primrec absCert := (absCode_rec.comp fst).pair snd

private theorem certBinary_rec {f g h : RatCode → RatCode → RatCode}
    (hf : Primrec₂ f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec₂ (fun x y : Cert => (f x.1 y.1, g x.2.1 y.2.1, h x.2.2 y.2.2)) :=
  ((hf.comp (fst.comp fst) (fst.comp snd)).pair
    ((hg.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))).pair
     (hh.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))))).to₂

theorem addCert_rec : Primrec₂ addCert := certBinary_rec addCode_rec addCode_rec addCode_rec
theorem maxCert_rec : Primrec₂ maxCert := certBinary_rec maxCode_rec addCode_rec addCode_rec

theorem mulCert_rec : Primrec₂ mulCert :=
  ((mulCode_rec.comp (fst.comp fst) (fst.comp snd)).pair
    ((mulCode_rec.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))).pair
      (addCode_rec.comp
       (mulCode_rec.comp (fst.comp (snd.comp fst)) (snd.comp (snd.comp snd)))
       (mulCode_rec.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp fst)))))).to₂

def top (s : List Cert) : Cert := s.getD 0 (constantCert zeroCode)

def step (env : List RatCode) (i : Instruction) (s : List Cert) : List Cert :=
  let a := top s
  let b := top s.tail
  let u := s.tail
  let v := u.tail
  if i.1 = 0 then constantCert i.2 :: s else
  if i.1 = 1 then variableCert (env.getD i.2.1 zeroCode) :: s else
  if i.1 = 2 then addCert b a :: v else
  if i.1 = 3 then negCert a :: u else
  if i.1 = 4 then mulCert b a :: v else
  if i.1 = 5 then absCert a :: u else maxCert b a :: v

theorem step_rec : Primrec (fun p : List RatCode × Instruction × List Cert => step p.1 p.2.1 p.2.2) := by
  let P := List RatCode × Instruction × List Cert
  have hi : Primrec (fun p : P => p.2.1.1) := fst.comp (fst.comp snd)
  have hp : Primrec (fun p : P => p.2.1.2) := snd.comp (fst.comp snd)
  have hs : Primrec (fun p : P => p.2.2) := snd.comp snd
  have ht : Primrec top := list_getD _ |>.comp Primrec.id (const (0 : ℕ))
  have hu := list_tail.comp hs
  have hv := list_tail.comp hu
  have ha := ht.comp hs
  have hb := ht.comp hu
  have henv := (list_getD zeroCode).comp (fst : Primrec (Prod.fst : P → List RatCode)) (fst.comp hp)
  exact (Primrec.cond ((Primrec.eq.comp hi (const 0)).decide)
    (list_cons.comp (constantCert_rec.comp hp) hs)
    (Primrec.cond ((Primrec.eq.comp hi (const 1)).decide)
      (list_cons.comp (variableCert_rec.comp henv) hs)
      (Primrec.cond ((Primrec.eq.comp hi (const 2)).decide)
        (list_cons.comp (addCert_rec.comp hb ha) hv)
        (Primrec.cond ((Primrec.eq.comp hi (const 3)).decide)
          (list_cons.comp (negCert_rec.comp ha) hu)
          (Primrec.cond ((Primrec.eq.comp hi (const 4)).decide)
            (list_cons.comp (mulCert_rec.comp hb ha) hv)
            (Primrec.cond ((Primrec.eq.comp hi (const 5)).decide)
              (list_cons.comp (absCert_rec.comp ha) hu)
              (list_cons.comp (maxCert_rec.comp hb ha) hv))))))).of_eq fun p => by
    unfold step
    dsimp
    by_cases h0 : p.2.1.1 = 0 <;> by_cases h1 : p.2.1.1 = 1 <;>
    by_cases h2 : p.2.1.1 = 2 <;> by_cases h3 : p.2.1.1 = 3 <;>
    by_cases h4 : p.2.1.1 = 4 <;> by_cases h5 : p.2.1.1 = 5 <;>
    simp [h0,h1,h2,h3,h4,h5]

def run (env : List RatCode) (p : Program) (s : List Cert) : List Cert :=
  p.foldl (fun stack instr => step env instr stack) s

def execute (env : List RatCode) (p : Program) : Cert := top (run env p [])

theorem execute_rec : Primrec₂ execute := by
  have hstep : Primrec₂ (fun (q : List RatCode × Program) (r : List Cert × Instruction) =>
      step q.1 r.2 r.1) := (step_rec.comp ((fst.comp fst).pair ((snd.comp snd).pair (fst.comp snd)))).to₂
  exact ((show Primrec top from (list_getD _).comp Primrec.id (const (0 : ℕ))).comp
    (list_foldl snd (const []) hstep)).to₂

def Expr.compile {d : ℕ} : Expr d → Program
  | .const q => [(0,ofRat q)]
  | .var v => [(1,(v.val,0,0))]
  | .add a b => a.compile ++ b.compile ++ [(2,zeroCode)]
  | .neg a => a.compile ++ [(3,zeroCode)]
  | .mul a b => a.compile ++ b.compile ++ [(4,zeroCode)]
  | .abs a => a.compile ++ [(5,zeroCode)]
  | .max a b => a.compile ++ b.compile ++ [(6,zeroCode)]

def certVal (c : Cert) : ℚ × ℚ × ℚ := (ratValue c.1, ratValue c.2.1, ratValue c.2.2)

theorem Expr.compile_spec_aux {d : ℕ} (e : Expr d) (env : List RatCode) (stack : List Cert) :
    ∃ c, run env e.compile stack = c :: stack ∧
      certVal c = (e.rat (fun i => ratValue (env.getD i.val zeroCode)), e.bound, e.lip) := by
  induction e generalizing stack with
  | const a => exact ⟨constantCert (ofRat a), rfl, by simp [certVal, constantCert, Expr.rat, Expr.bound, Expr.lip, ratValue_ofRat]⟩
  | var i => exact ⟨variableCert (env.getD i.val zeroCode),rfl, by simp [certVal,variableCert, Expr.rat, Expr.bound, Expr.lip]⟩
  | add a b ha hb | mul a b ha hb | max a b ha hb =>
    obtain ⟨x,hx,ex⟩ := ha stack
    obtain ⟨y,hy,ey⟩ := hb (x :: stack)
    have ex₁ := congrArg Prod.fst ex
    have ex₂ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.1) ex
    have ex₃ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.2) ex
    have ey₁ := congrArg Prod.fst ey
    have ey₂ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.1) ey
    have ey₃ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.2) ey
    simp only [certVal] at ex₁ ex₂ ex₃ ey₁ ey₂ ey₃
    simp only [Expr.compile, run, List.foldl_append] at hx hy ⊢
    rw [hx,hy]
    first | refine ⟨addCert x y,rfl,?_⟩ | refine ⟨mulCert x y,rfl,?_⟩ | refine ⟨maxCert x y,rfl,?_⟩
    all_goals simp [certVal,addCert,mulCert,maxCert,Expr.rat,Expr.bound,Expr.lip,ex₁,ex₂,ex₃,ey₁,ey₂,ey₃]
  | neg a ha | abs a ha =>
    obtain ⟨x,hx,ex⟩ := ha stack
    have ex₁ := congrArg Prod.fst ex
    have ex₂ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.1) ex
    have ex₃ := congrArg (fun q : ℚ × ℚ × ℚ => q.2.2) ex
    simp only [certVal] at ex₁ ex₂ ex₃
    simp only [Expr.compile, run, List.foldl_append] at hx ⊢
    rw [hx]
    first | refine ⟨negCert x,rfl,?_⟩ | refine ⟨absCert x,rfl,?_⟩
    all_goals simp [certVal,negCert,absCert,Expr.rat,Expr.bound,Expr.lip,ex₁,ex₂,ex₃]

theorem Expr.compile_spec {d : ℕ} (e : Expr d) (env : List RatCode) :
    certVal (execute env e.compile) =
      (e.rat (fun i => ratValue (env.getD i.val zeroCode)), e.bound, e.lip) := by
  obtain ⟨c,hc,he⟩ := e.compile_spec_aux env []
  simpa [execute,hc,top] using he

end HaltingLCS.NativeGridFeasibility
