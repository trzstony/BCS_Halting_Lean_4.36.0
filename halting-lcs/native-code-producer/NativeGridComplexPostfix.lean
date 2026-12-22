import NativeGridRightPostfix

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes Primrec

abbrev CProgram := Program × Program

def cpZero : CProgram := (atom zeroCode,atom zeroCode)
def cpOne : CProgram := (atom oneCode,atom zeroCode)
def cpAdd (a b : CProgram) : CProgram := (binary 2 a.1 b.1,binary 2 a.2 b.2)
def cpNeg (a : CProgram) : CProgram := (unary 3 a.1,unary 3 a.2)
def cpSub (a b : CProgram) : CProgram := cpAdd a (cpNeg b)
def cpMul (a b : CProgram) : CProgram :=
  (binary 2 (binary 4 a.1 b.1) (unary 3 (binary 4 a.2 b.2)),
    binary 2 (binary 4 a.1 b.2) (binary 4 a.2 b.1))
def cpConj (a : CProgram) : CProgram := (a.1,unary 3 a.2)
def cpVar (i j : ℕ) : CProgram :=
  (binary 2 (binary 4 (atom (2,0,0)) (coord i)) (atom (0,1,0)),
    binary 2 (binary 4 (atom (2,0,0)) (coord j)) (atom (0,1,0)))
def cpSum (l : List CProgram) : CProgram := l.foldr cpAdd cpZero
def cpError (a : CProgram) : Program := binary 2 (unary 5 a.1) (unary 5 a.2)

theorem cpAdd_rec : Primrec₂ cpAdd := ((binary_rec 2 |>.comp (fst.comp fst) (fst.comp snd)).pair
  (binary_rec 2 |>.comp (snd.comp fst) (snd.comp snd))).to₂
theorem cpNeg_rec : Primrec cpNeg := (unary_rec.comp (const 3) fst).pair (unary_rec.comp (const 3) snd)
theorem cpSub_rec : Primrec₂ cpSub := (cpAdd_rec.comp fst (cpNeg_rec.comp snd)).to₂
theorem cpConj_rec : Primrec cpConj := fst.pair (unary_rec.comp (const 3) snd)
theorem cpVar_rec : Primrec₂ cpVar := by
  have part : Primrec (fun n => binary 2 (binary 4 (atom (2,0,0)) (coord n)) (atom (0,1,0))) :=
    (binary_rec 2).comp ((binary_rec 4).comp (const _) coord_rec) (const _)
  exact ((part.comp fst).pair (part.comp snd)).to₂
theorem cpMul_rec : Primrec₂ cpMul := by
  have a : Primrec (fun p : CProgram × CProgram => binary 4 p.1.1 p.2.1) :=
    (binary_rec 4).comp (fst.comp fst) (fst.comp snd)
  have b : Primrec (fun p : CProgram × CProgram => binary 4 p.1.2 p.2.2) :=
    (binary_rec 4).comp (snd.comp fst) (snd.comp snd)
  have c : Primrec (fun p : CProgram × CProgram => binary 4 p.1.1 p.2.2) :=
    (binary_rec 4).comp (fst.comp fst) (snd.comp snd)
  have e : Primrec (fun p : CProgram × CProgram => binary 4 p.1.2 p.2.1) :=
    (binary_rec 4).comp (snd.comp fst) (fst.comp snd)
  exact (((binary_rec 2).comp a (unary_rec.comp (const 3) b)).pair
    ((binary_rec 2).comp c e)).to₂

theorem cpSum_rec : Primrec cpSum :=
  list_foldr Primrec.id (const _) (cpAdd_rec.comp (fst.comp snd) (snd.comp snd)).to₂

theorem cpError_rec : Primrec cpError :=
  (binary_rec 2).comp (unary_rec.comp (const 5) fst) (unary_rec.comp (const 5) snd)

def CExpr.compile {d : ℕ} (z : CExpr d) : CProgram := (z.1.compile,z.2.compile)

theorem cpSum_eq {d : ℕ} {A : Type} (l : List A) (f : A → CExpr d) :
    (CExpr.sum l f).compile = cpSum (l.map fun a => (f a).compile) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cpAdd (f a).compile (CExpr.sum l f).compile =
      cpAdd (f a).compile (cpSum (l.map fun a => (f a).compile))
    rw [ih]

end HaltingLCS.NativeGridFeasibility
