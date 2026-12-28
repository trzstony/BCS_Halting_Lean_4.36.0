import NativeQuadraticTile
import NativeQuadraticNativeBridge
import LiteralCoefficientBounds

/-! Actual finite indexed quadratic relation syntax. Conditional slots
are retained as zero polynomials, with deterministic order. -/
namespace HaltingLCS.NativeQuadratic
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
open Papers.LowTotalDegree.BCSHalting RelatorExpr
local notation "L" => Letter.old

def expr (n : ℕ) (x : Letter (Fin n) → RelatorExpr (Letter (Fin n))) (ban : Bool → Fin n → Fin n → Prop) [∀ j i k, Decidable (ban j i k)] : Index (Fin n) → RelatorExpr (Letter (Fin n))
  | .inl (.ee) => let y := restrict x; y .e * y .e - y .e
  | .inl (.vc) => let y := restrict x; y .v - (1 - y .e) * y .v
  | .inl (.uc i) => let y := restrict x; y (.u i) - y .e * y (.u i)
  | .inl (.sc j) => let y := restrict x; y (.s j) - (1-y .e)*y (.s j)
  | .inl (.sic j) => let y := restrict x; y (.si j) - (1-y .e)*y (.si j)
  | .inl (.sl j) => let y := restrict x; y (.si j) * y (.s j) - (1 - y .e)
  | .inl (.sr j) => let y := restrict x; y (.s j) * y (.si j) - (1 - y .e)
  | .inl (.ss) => let y := restrict x; y (.s false) * y (.s true) - y (.s true) * y (.s false)
  | .inl (.tl j) => let y := restrict x; y (.ti j) * y (.t j) - 1
  | .inl (.tr j) => let y := restrict x; y (.t j) * y (.ti j) - 1
  | .inl (.tt) => let y := restrict x; y (.t false) * y (.t true) - y (.t true) * y (.t false)
  | .inl (.te j) => let y := restrict x; y (.t j)*y .e-y .e*y (.t j)
  | .inl (.ts j k) => let y := restrict x; y (.t j)*y (.s k)-y (.s k)*y (.t j)
  | .inl (.tsi j k) => let y := restrict x; y (.t j)*y (.si k)-y (.si k)*y (.t j)
  | .inl (.tu j i) => let y := restrict x; y (.t j)*y (.u i)-y (.u i)*y (.t j)
  | .inl (.tv j) => let y := restrict x; y (.t j)*y .v-x (.a j)*y (.t j)
  | .inl (.qq i) => let y := restrict x; y (.q i) * y (.q i) - y (.q i)
  | .inl (.orth i k) => let y := restrict x; if i ≠ k then y (.q i) * y (.q k) else 0
  | .inl (.total) => let y := restrict x; RelatorExpr.sum ((List.finRange n).map (fun i => y (.q i))) - 1
  | .inl (.qe i) => let y := restrict x; y (.q i) * y .e - y .e * y (.q i)
  | .inl (.qv i) => let y := restrict x; y (.q i) * y .v - y .v * y (.q i)
  | .inl (.qu i k) => let y := restrict x; y (.q i) * y (.u k) - y (.u k) * y (.q i)
  | .inl (.qs i j) => let y := restrict x; y (.q i) * y (.s j) - y (.s j) * y (.q i)
  | .inl (.qsi i j) => let y := restrict x; y (.q i) * y (.si j) - y (.si j) * y (.q i)
  | .inl (.uv i) => let y := restrict x; x (.p i)-y (.u i)*y .v
  | .inl (.forbidden j i k) => let y := restrict x; if ban j i k then x (.h i j)*y (.q k) else 0
  | .inr .vRight => x (L .v) - x (L .v)*x (L .e)
  | .inr (.uRight i) => x (L (.u i)) - x (L (.u i))*(1-x (L .e))
  | .inr (.sRight j) => x (L (.s j)) - x (L (.s j))*(1-x (L .e))
  | .inr (.siRight j) => x (L (.si j)) - x (L (.si j))*(1-x (L .e))
  | .inr (.aDef j) => x (.a j) - x (L (.s j))*x (L .v)
  | .inr (.pDef i) => x (.p i) - x (L .e)*x (L (.q i))
  | .inr (.hDef i j) => x (.h i j) - x (.p i)*x (L (.t j))


def dirIndices (n : ℕ) (j : Bool) : List (Tiles.Index (Fin n)) :=
  [.sc j,.sic j,.sl j,.sr j,.tl j,.tr j,.te j,.tv j] ++
    ([false,true].flatMap (fun k => [.ts j k,.tsi j k]) ++ (List.finRange n).map (fun i => .tu j i))

def tileIndices (n : ℕ) (i : Fin n) : List (Tiles.Index (Fin n)) :=
  [.uc i,.qq i,.qe i,.qv i,.uv i] ++
    ([false,true].flatMap (fun j => [.qs i j,.qsi i j]) ++
      (List.finRange n).flatMap (fun k => [.orth i k,.qu i k,.forbidden false i k,.forbidden true i k]))

def oldIndices (n : ℕ) : List (Tiles.Index (Fin n)) :=
  [.ee,.vc,.ss,.tt,.total] ++
    ([false,true].flatMap (dirIndices n) ++ (List.finRange n).flatMap (tileIndices n))

def extraDirIndices (n : ℕ) (j : Bool) : List (Extra (Fin n)) :=
  [.sRight j,.siRight j,.aDef j]

def extraTileIndices (n : ℕ) (i : Fin n) : List (Extra (Fin n)) :=
  [.uRight i,.pDef i,.hDef i false,.hDef i true]

def extraIndices (n : ℕ) : List (Extra (Fin n)) :=
  [.vRight] ++ ([false,true].flatMap (extraDirIndices n) ++
    (List.finRange n).flatMap (extraTileIndices n))

def indices (n : ℕ) : List (Index (Fin n)) :=
  (oldIndices n).map Sum.inl ++ (extraIndices n).map Sum.inr

private theorem direction_mem (j : Bool) : j ∈ [false,true] := by cases j <;> simp

private theorem mem_dir {n : ℕ} {j : Bool} {i : Tiles.Index (Fin n)}
    (h : i ∈ dirIndices n j) : i ∈ oldIndices n :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,direction_mem j,h⟩))

private theorem mem_tile {n : ℕ} {j : Fin n} {i : Tiles.Index (Fin n)}
    (h : i ∈ tileIndices n j) : i ∈ oldIndices n :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,h⟩))

theorem mem_oldIndices {n : ℕ} (i : Tiles.Index (Fin n)) : i ∈ oldIndices n := by
  cases i with
  | ee | vc | ss | tt | total => simp [oldIndices]
  | sc j | sic j | sl j | sr j | tl j | tr j | te j | tv j =>
    apply mem_dir (j := j)
    simp [dirIndices]
  | ts j k | tsi j k =>
    apply mem_dir (j := j)
    apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨k,direction_mem k,by simp⟩
  | tu j k =>
    apply mem_dir (j := j)
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
  | uc i | qq i | qe i | qv i | uv i =>
    apply mem_tile (j := i)
    simp [tileIndices]
  | qs i j | qsi i j =>
    apply mem_tile (j := i)
    apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨j,direction_mem j,by simp⟩
  | orth i k | qu i k =>
    apply mem_tile (j := i)
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange k,by simp⟩
  | forbidden j i k =>
    apply mem_tile (j := i)
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange k,by cases j <;> simp⟩

theorem mem_extraIndices {n : ℕ} (i : Extra (Fin n)) : i ∈ extraIndices n := by
  cases i with
  | vRight => simp [extraIndices]
  | sRight j | siRight j | aDef j =>
    apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨j,direction_mem j,by simp [extraDirIndices]⟩
  | uRight i | pDef i =>
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp [extraTileIndices]⟩
  | hDef i j =>
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by cases j <;> simp [extraTileIndices]⟩

theorem mem_indices {n : ℕ} (i : Index (Fin n)) : i ∈ indices n := by
  rcases i with i|i
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_oldIndices i,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,mem_extraIndices i,rfl⟩)

theorem indices_length (n : ℕ) : (indices n).length = 4*n^2+15*n+36 := by
  simp only [indices,oldIndices,extraIndices,dirIndices,tileIndices,extraDirIndices,extraTileIndices,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.length_flatMap,List.map_map,Function.comp_apply,List.length_finRange,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,List.cons_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.map_const',
    List.sum_replicate_nat]
  ring

instance banDecidable (T : Wang.TileSet) (j : Bool) (i k : Fin T.length) :
    Decidable (ban T j i k) := by
  cases j <;> unfold ban <;> infer_instance

def relators (T : Wang.TileSet) : List (RelatorExpr (Letter (Fin T.length))) :=
  (indices T.length).map (expr T.length RelatorExpr.var (ban T))

def markerExpr {n : ℕ} (marks : List (Fin n)) : RelatorExpr (Letter (Fin n)) :=
  RelatorExpr.sum (marks.map (fun i => RelatorExpr.var (.p i)))

private theorem sum_finRange {R : Type*} [AddCommMonoid R] {n} (f : Fin n → R) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih,
      Fin.sum_univ_succ]
    rfl

theorem eval_expr {n : ℕ} {R : Type} [Ring R]
    (x : Letter (Fin n) → R) (ban : Bool → Fin n → Fin n → Prop)
    [∀ j i k, Decidable (ban j i k)] (i : Index (Fin n)) :
    eval x (expr n RelatorExpr.var ban i) = formula x ban i := by
  rcases i with i|i
  · cases i with
    | orth i k =>
      by_cases h : i = k <;> simp [expr,formula,restrict,Function.comp_apply,h,eval]
    | forbidden j i k =>
      by_cases h : ban j i k <;> simp [expr,formula,restrict,Function.comp_apply,h,eval]
    | _ => simp only [expr,formula,restrict,Function.comp_apply,
        eval_sub,eval_add,eval_mul,eval_one,eval_zero,eval_sum,List.map_map,eval,sum_finRange]
  · cases i <;> rfl

theorem relators_vanish_iff {T : Wang.TileSet} {R : Type} [Ring R]
    (x : Letter (Fin T.length) → R) :
    (∀ p ∈ relators T, eval x p = 0) ↔ ∀ i, formula x (ban T) i = 0 := by
  constructor
  · intro h i
    rw [← eval_expr]
    exact h _ (List.mem_map.mpr ⟨i,mem_indices i,rfl⟩)
  · intro h p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rw [eval_expr]
    exact h i

open HaltingLCS.DetectingSupport in
private theorem sum_letter_degree {G : Type} (l : List G) :
    degree (RelatorExpr.sum (l.map RelatorExpr.var)) ≤ 1 := by
  apply degree_sum_le
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact le_rfl

open HaltingLCS.DetectingSupport in
theorem expr_degree {n : ℕ} (b : Bool → Fin n → Fin n → Prop)
    [∀ j i k, Decidable (b j i k)] (i : Index (Fin n)) :
    degree (expr n RelatorExpr.var b i) ≤ 2 := by
  rcases i with i|i
  · cases i with
    | orth i k =>
      by_cases h : i = k <;> simp [expr,restrict,Function.comp_apply,h,degree,
        degree_one,degree_zero,degree_sub,degree_mul]
    | forbidden j i k =>
      by_cases h : b j i k <;> simp [expr,restrict,Function.comp_apply,h,degree,
        degree_one,degree_zero,degree_sub,degree_mul]
    | total =>
      change max (degree (RelatorExpr.sum ((List.finRange n).map
        (fun i => RelatorExpr.var (.old (.q i) : Letter (Fin n)))))) 0 ≤ 2
      apply max_le
      · apply degree_sum_le
        intro p hp
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
        change 1 ≤ 2
        decide
      · decide
    | _ =>
      simp [expr,restrict,Function.comp_apply,degree,degree_one,degree_zero,
        degree_add,degree_sub,degree_mul]
  · cases i <;> simp [expr,degree,degree_one,degree_zero,degree_sub,degree_mul]

open HaltingLCS.DetectingSupport in
theorem relators_degree (T : Wang.TileSet) (p : RelatorExpr (Letter (Fin T.length)))
    (hp : p ∈ relators T) : degree p ≤ 2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact expr_degree _ i

open HaltingLCS.DetectingSupport in
theorem marker_degree {n : ℕ} (marks : List (Fin n)) : degree (markerExpr marks) ≤ 1 := by
  unfold markerExpr
  apply degree_sum_le
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact le_rfl

end HaltingLCS.NativeQuadratic

#print axioms HaltingLCS.NativeQuadratic.mem_indices
#print axioms HaltingLCS.NativeQuadratic.indices_length
#print axioms HaltingLCS.NativeQuadratic.relators_vanish_iff
#print axioms HaltingLCS.NativeQuadratic.relators_degree
#print axioms HaltingLCS.NativeQuadratic.marker_degree
