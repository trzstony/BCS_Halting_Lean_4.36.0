import NativeGridPostfix
import NativeGridGameResidual

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes Primrec

def sumProgramsRight (l : List Program) : Program := l.foldr (binary 2) (atom zeroCode)

theorem sumProgramsRight_rec : Primrec sumProgramsRight :=
  list_foldr Primrec.id (const _) ((binary_rec 2).comp (fst.comp snd) (snd.comp snd)).to₂

theorem compile_sumExpr {d : ℕ} {A : Type} (l : List A) (f : A → Expr d) :
    (GridGame.sumExpr l f).compile = sumProgramsRight (l.map fun a => (f a).compile) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change binary 2 (f a).compile (GridGame.sumExpr l f).compile =
      binary 2 (f a).compile (sumProgramsRight (l.map fun a => (f a).compile))
    rw [ih]

end HaltingLCS.NativeGridFeasibility
