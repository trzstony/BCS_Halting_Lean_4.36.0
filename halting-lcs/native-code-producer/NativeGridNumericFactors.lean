import NativeGridNumericResidual

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility
open Primrec

/-- Numeric parameter packet: Alice questions, Bob questions, local dimensions. -/
abbrev Board := ℕ × ℕ × ℕ × ℕ
def nx (s : Board) : ℕ := s.1
def ny (s : Board) : ℕ := s.2.1
def dp (s : Board) : ℕ := s.2.2.1
def dq (s : Board) : ℕ := s.2.2.2
def dj (s : Board) : ℕ := dp s * dq s

def stateCount (s : Board) : ℕ := dj s * dj s
def aliceCount (s : Board) : ℕ := nx s * 8 * dp s * dp s
def bobCount (s : Board) : ℕ := ny s * 2 * dq s * dq s
def coordCount (s : Board) : ℕ := 2 * (stateCount s + aliceCount s + bobCount s)

def coords (k : ℕ) : CProgram := cpVar (2*k) (2*k+1)
def stateFactor (s : Board) (ij : ℕ × ℕ) : CProgram := coords (ij.1 * dj s + ij.2)
def aliceFactor (s : Board) (x a i j : ℕ) : CProgram :=
  coords (stateCount s + (((x*8 + a)*dp s + i)*dp s + j))
def bobFactor (s : Board) (y b i j : ℕ) : CProgram :=
  coords (stateCount s + aliceCount s + (((y*2 + b)*dq s + i)*dq s + j))

theorem nx_rec : Primrec nx := fst
theorem ny_rec : Primrec ny := fst.comp snd
theorem dp_rec : Primrec dp := fst.comp (snd.comp snd)
theorem dq_rec : Primrec dq := snd.comp (snd.comp snd)
theorem dj_rec : Primrec dj := nat_mul.comp dp_rec dq_rec
theorem stateCount_rec : Primrec stateCount := nat_mul.comp dj_rec dj_rec
theorem aliceCount_rec : Primrec aliceCount :=
  nat_mul.comp (nat_mul.comp (nat_mul.comp nx_rec (const 8)) dp_rec) dp_rec
theorem bobCount_rec : Primrec bobCount :=
  nat_mul.comp (nat_mul.comp (nat_mul.comp ny_rec (const 2)) dq_rec) dq_rec
theorem coordCount_rec : Primrec coordCount :=
  nat_mul.comp (const 2) (nat_add.comp (nat_add.comp stateCount_rec aliceCount_rec) bobCount_rec)

theorem coords_rec : Primrec coords :=
  cpVar_rec.comp (nat_mul.comp (const 2) Primrec.id)
    (succ.comp (nat_mul.comp (const 2) Primrec.id))

theorem stateFactor_rec : Primrec₂ stateFactor :=
  (coords_rec.comp (nat_add.comp (nat_mul.comp (fst.comp snd) (dj_rec.comp fst))
    (snd.comp snd))).to₂

private theorem matrixIndex_rec {A : Type} [Primcodable A] {d a : A → ℕ} {w : ℕ}
    (hd : Primrec d) (ha : Primrec a) :
    Primrec₂ (fun s (xbij : ℕ × ℕ × ℕ × ℕ) =>
      coords (a s + (((xbij.1*w + xbij.2.1)*d s + xbij.2.2.1)*d s + xbij.2.2.2))) := by
  let T := A × (ℕ × ℕ × ℕ × ℕ)
  have ht : Primrec (fun z : T => d z.1) := hd.comp fst
  have hx : Primrec (fun z : T => z.2.1) := fst.comp snd
  have hb : Primrec (fun z : T => z.2.2.1) := fst.comp (snd.comp snd)
  have hi : Primrec (fun z : T => z.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hj : Primrec (fun z : T => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact (coords_rec.comp (nat_add.comp (ha.comp fst)
    (nat_add.comp (nat_mul.comp
      (nat_add.comp (nat_mul.comp (nat_add.comp (nat_mul.comp hx (const w)) hb) ht) hi) ht)
      hj))).to₂

theorem aliceFactor_rec : Primrec₂ (fun s (xaij : ℕ × ℕ × ℕ × ℕ) =>
    aliceFactor s xaij.1 xaij.2.1 xaij.2.2.1 xaij.2.2.2) :=
  matrixIndex_rec dp_rec stateCount_rec

theorem bobFactor_rec : Primrec₂ (fun s (ybij : ℕ × ℕ × ℕ × ℕ) =>
    bobFactor s ybij.1 ybij.2.1 ybij.2.2.1 ybij.2.2.2) :=
  matrixIndex_rec dq_rec (nat_add.comp stateCount_rec aliceCount_rec)

end HaltingLCS.NativeGridFeasibility
