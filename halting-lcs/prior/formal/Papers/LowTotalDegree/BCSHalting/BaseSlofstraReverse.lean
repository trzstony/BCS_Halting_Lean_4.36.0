module

public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler
import Mathlib.Tactic

/-! Exact interpretation of the Slofstra compiler in arbitrary target
groups. The original generators and the distinguished central involution
are preserved by the reverse restriction. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseSlofstraReverse

open Finset BaseGame BaseSlofstraCompiler

variable {X Y V W C G : Type} [Group G]

/-- A group interpretation of all defining relations of a signed layout. -/
structure Model (D : Layout X V) (G : Type) [Group G] where
  val : V → G
  J : G
  J_inv : J * J = 1
  central : ∀ j, Commute J (val j)
  inv : ∀ j, val j * val j = 1
  rowCommute : ∀ x j, j ∈ D.support x → ∀ k, k ∈ D.support x →
    Commute (val j) (val k)
  rowProduct : ∀ x, (D.support x).noncommProd val
    (fun j hj k hk _ => rowCommute x j hj k hk) = if D.rhs x then J else 1

set_option backward.isDefEq.respectTransparency false in
def Model.restrict [DecidableEq W] {D : Layout X V} {old : V ↪ W} {extra : Y → Triple W}
    (A : Model (adjoin D old extra) G) : Model D G where
  val := fun j => A.val (old j)
  J := A.J
  J_inv := A.J_inv
  central j := A.central (old j)
  inv j := A.inv (old j)
  rowCommute x j hj k hk := A.rowCommute (.inl x) (old j) (Finset.mem_map_of_mem _ hj)
    (old k) (Finset.mem_map_of_mem _ hk)
  rowProduct x := by
    have h := A.rowProduct (.inl x)
    change ((D.support x).map old).noncommProd A.val _ = (if D.rhs x then A.J else 1) at h
    simpa only [Finset.noncommProd, Finset.map_val, Multiset.map_map, Function.comp_def]
      using h

set_option backward.isDefEq.respectTransparency false in
theorem Model.extra_valid [DecidableEq W] {D : Layout X V} {old : V ↪ W} {extra : Y → Triple W}
    (A : Model (adjoin D old extra) G) (y : Y) :
    let t := extra y
    A.val t.a * A.val t.b * A.val t.c = 1 := by
  dsimp only
  let t := extra y
  let l := [t.a, t.b, t.c]
  have hn : l.Nodup := by simp [l, t.ab, t.ac, t.bc]
  have h := A.rowProduct (.inr y)
  change l.toFinset.noncommProd A.val _ = 1 at h
  rw [Finset.noncommProd_toFinset l A.val _ hn] at h
  simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] using h

private theorem row_gives_mul {x y z : G} (hx : x * x = 1) (hp : x * y * z = 1) :
    x = y * z :=
  mul_left_cancel (by rw [hx, ← mul_assoc, hp])

private theorem row_gives_reverse {x y z : G} (hy : y * y = 1) (hz : z * z = 1)
    (hp : x * y * z = 1) : z * y = x := by
  calc
    _ = (x * y * z) * (z * y) := by rw [hp, one_mul]
    _ = x * (y * (z * z) * y) := by simp only [mul_assoc]
    _ = _ := by rw [hz, mul_one, hy, mul_one]

private theorem row_middle {x y z : G} (hx : x * x = 1) (hz : z * z = 1)
    (hp : x * y * z = 1) : x * z = y := by
  calc
    _ = (x * (x * y * z)) * z := by rw [hp, mul_one]
    _ = (x * x) * y * (z * z) := by simp only [mul_assoc]
    _ = _ := by rw [hx, hz, one_mul, mul_one]

/-- Algebraic reverse of the six rows, directly in any group. The rows
listed are exactly those in Slofstra's equation (4.1). -/
theorem six_returns_conjugacy (a b c p q r s t u v : G)
    (ha : a * a = 1) (hb : b * b = 1) (hq : q * q = 1) (hr : r * r = 1)
    (ht : t * t = 1) (hu : u * u = 1) (hv : v * v = 1)
    (R₀ : a * p * q = 1) (R₁ : b * q * r = 1) (R₂ : r * s * t = 1)
    (R₃ : a * t * u = 1) (R₄ : c * u * v = 1) (R₅ : p * s * v = 1) :
    a * b * a = c := by
  calc
    _ = (p * q) * (q * r) * (t * u) :=
      congrArg₂ (· * ·) (congrArg₂ (· * ·) (row_gives_mul ha R₀) (row_gives_mul hb R₁))
        (row_gives_mul ha R₃)
    _ = p * ((q * q) * r) * (t * u) := by simp only [mul_assoc]
    _ = p * (r * t) * u := by rw [hq, one_mul]; simp only [mul_assoc]
    _ = p * s * u := by rw [row_middle hr ht R₂]
    _ = v * u := by rw [show p * s = v by
      calc
        _ = (p * s * v) * v := by rw [mul_assoc, hv, mul_one]
        _ = _ := by rw [R₅, one_mul]]
    _ = _ := row_gives_reverse hu hv R₄

theorem six_conjugacies [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Model (sixLayout D c) G) (k : C) :
    (c k).Holds (fun j => A.val (.old j)) := by
  let a := A.val (.old (c k).conjugator)
  let b := A.val (.old (c k).source)
  let v := A.val (.old (c k).target)
  let z (i : Fin 7) := A.val (.aux k i)
  change a * b * a = v
  exact six_returns_conjugacy a b v (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)
    (A.inv _) (A.inv _) (A.inv _) (A.inv _) (A.inv _) (A.inv _) (A.inv _)
    (A.extra_valid (k, 0)) (A.extra_valid (k, 1)) (A.extra_valid (k, 2))
    (A.extra_valid (k, 3)) (A.extra_valid (k, 4)) (A.extra_valid (k, 5))

theorem nice_conjugacies [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Model (niceLayout D c) G)
    (hNice : ∀ k, (niceConjugacy c k).Holds A.val) (k : C) :
    (c k).Holds (fun j => A.val (.old j)) := by
  let i := (c k).conjugator
  let j := (c k).source
  let l := (c k).target
  apply BaseSlofstraForward.nice_reverse (A.val (.old i)) (A.val (.old j)) (A.val (.old l))
    (A.val .f) (A.val (.w i)) (A.val (.y j)) (A.val (.z j)) (A.val (.y l)) (A.val (.z l))
    (A.inv _) (A.inv _)
  · exact A.rowCommute (.inr (.inr (.inl i))) .f
      (by simp [niceLayout, adjoin, niceExtra, Triple.support]) (.w i)
      (by simp [niceLayout, adjoin, niceExtra, Triple.support])
  · exact row_gives_mul (A.inv _) (A.extra_valid (.inr (.inl i)))
  · exact row_gives_mul (A.inv _) (A.extra_valid (.inl j))
  · exact row_gives_mul (A.inv _) (A.extra_valid (.inl l))
  · exact hNice (.inl j)
  · exact hNice (.inl l)
  · exact hNice (.inr k)

/-- The original model obtained by forgetting both sets of fresh variables. -/
def restrictCompiled [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Model (compile D c) G) : Model D G :=
  A.restrict.restrict

theorem restrictCompiled_conjugacies [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Model (compile D c) G) (k : C) :
    (c k).Holds (restrictCompiled c A).val :=
  nice_conjugacies c (A.restrict) (six_conjugacies (niceConjugacy c) A) k

end Papers.LowTotalDegree.BCSHalting.BaseSlofstraReverse
