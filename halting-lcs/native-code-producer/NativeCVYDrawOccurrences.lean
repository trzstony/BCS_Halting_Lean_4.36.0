import NativeRootMassArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! The finite occurrence tree of the manuscript CVY law, with rational
weights before any questions or packets are grouped. The residue and
point ranges are the explicit arithmetic indices of the native field
and geometric lists. Pointed directions include index zero. -/
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeCVYDrawOccurrences

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac value)

abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ
def encCounts : Counts ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

def outerLines (c : Counts) := c.1
def outerPoints (c : Counts) := c.2.1
def innerLines (c : Counts) := c.2.2.1
def innerPoints (c : Counts) := c.2.2.2.1
def fieldSize (c : Counts) := c.2.2.2.2

abbrev Outer := ℕ ⊕ (ℕ × ℕ)
abbrev Local := (ℕ × ℕ) ⊕ (ℕ × ℕ × Option ℕ)
abbrev Occurrence := (Outer × Local) × Fraction
abbrev WeightedOuter := Outer × Fraction
abbrev PointMass := ℕ × Fraction
abbrev Input := Counts × List PointMass

def encOuter : Outer ↪ List Bool := encSum encUnary (encPair encNat encUnary)
def encLocal : Local ↪ List Bool :=
  encSum (encPair encUnary encUnary) (encPair encUnary (encPair encUnary (encOption encUnary)))
def encOccurrence : Occurrence ↪ List Bool := encPair (encPair encOuter encLocal) encFrac
def encWeightedOuter : WeightedOuter ↪ List Bool := encPair encOuter encFrac
def encPointMass : PointMass ↪ List Bool := encPair encNat encFrac
def encInput : Input ↪ List Bool := encPair encCounts (encList encPointMass)

def mul (x y : Fraction) : Fraction := (x.1*y.1,x.2*y.2)
theorem mul_polytime :
    ComputableInPolyTime (fun p : Fraction × Fraction => mul p.1 p.2)
      (encPair encFrac encFrac) encFrac := by
  let l := fst encFrac encFrac
  let r := snd encFrac encFrac
  exact (binary_mul' l.fst' r.fst').prod (binary_mul' l.snd' r.snd')

theorem mul_exact (x y : Fraction) : value (mul x y) = value x * value y := by
  simp only [value, mul, Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

def unitMass (n : ℕ) : Fraction := (1,n)
theorem unitMass_polytime : ComputableInPolyTime unitMass encUnary encFrac :=
  (const 1).prod unary_to_binary

def ordinaryOuter (c : Counts) : List WeightedOuter :=
  (List.range (outerLines c)).map fun i => (.inl i,unitMass (2*outerLines c))

theorem ordinaryOuter_polytime :
    ComputableInPolyTime ordinaryOuter encCounts (encList encWeightedOuter) := by
  have hn := fst encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  have hc := fst encCounts encUnary
  have hi := snd encCounts encUnary
  have hm := unitMass_polytime.comp (unary_mul' (const 2) (hn.comp hc))
  exact mapWithInput (unary_range' hn) ((sumInl encUnary (encPair encNat encUnary)).comp hi |>.prod hm)

abbrev PointedContext := Counts × PointMass
def encPointedContext : PointedContext ↪ List Bool := encPair encCounts encPointMass

def pointedAt (p : PointedContext) : List WeightedOuter :=
  (List.range (outerPoints p.1)).map fun v =>
    (.inr (p.2.1,v),mul p.2.2 (unitMass (2*outerPoints p.1)))

theorem pointedAt_polytime :
    ComputableInPolyTime pointedAt encPointedContext (encList encWeightedOuter) := by
  have hc := fst encCounts encPointMass
  have hv := hc.snd'.fst'
  have h := fst encPointedContext encUnary
  have hv' := snd encPointedContext encUnary
  have label := (sumInr encUnary (encPair encNat encUnary)).comp (h.snd'.fst'.prod hv')
  have mass := mul_polytime.comp (h.snd'.snd'.prod
    (unitMass_polytime.comp (unary_mul' (const 2) (hv.comp h))))
  exact mapWithInput (unary_range' hv) (label.prod mass)

/-- The input law is an occurrence list, not a keyed map. A zero input
coefficient has no positive support and is removed before expansion. -/
def outer (p : Input) : List WeightedOuter :=
  ordinaryOuter p.1 ++ (p.2.filter (fun i => 0 < i.2.1)).flatMap (fun w => pointedAt (p.1,w))

theorem outer_polytime : ComputableInPolyTime outer encInput (encList encWeightedOuter) := by
  let h := fst encCounts (encList encPointMass)
  let hw := snd encCounts (encList encPointMass)
  let hp := fst encInput encPointMass
  let w := snd encInput encPointMass
  have ht : ComputableInPolyTime (fun p : Input × PointMass => decide (0 < p.2.2.1))
      (encPair encInput encPointMass) encBool := binary_lt' (const 0) w.snd'.fst'
  have hf : ComputableInPolyTime (fun p : Input => p.2.filter (fun i => 0 < i.2.1))
      encInput (encList encPointMass) := filterWithInput hw ht
  exact listAppend' (ordinaryOuter_polytime.comp h)
    (flatMapWithInput hf (pointedAt_polytime.comp ((h.comp hp).prod w)))

abbrev Context := Counts × WeightedOuter
def encContext : Context ↪ List Bool := encPair encCounts encWeightedOuter

def ordinaryAt (p : Context × ℕ) : List Occurrence :=
  (List.range (fieldSize p.1.1)).map fun u =>
    ((p.1.2.1,.inl (p.2,u)),mul p.1.2.2
      (unitMass (2*innerLines p.1.1*fieldSize p.1.1)))

theorem ordinaryAt_polytime :
    ComputableInPolyTime ordinaryAt (encPair encContext encUnary) (encList encOccurrence) := by
  let et := encPair encContext encUnary
  have h := fst encContext encUnary
  have hq := h.fst'.snd'.snd'.snd'.snd'
  have hl := h.fst'.snd'.snd'.fst'
  have ha := fst et encUnary
  have hu := snd et encUnary
  have key := (h.snd'.fst'.comp ha).prod
    ((sumInl (encPair encUnary encUnary) (encPair encUnary (encPair encUnary (encOption encUnary)))).comp
      ((ha.snd').prod hu))
  have hsize := unary_mul' (unary_mul' (const 2) (hl.comp ha)) (hq.comp ha)
  have mass := mul_polytime.comp ((h.snd'.snd'.comp ha).prod (unitMass_polytime.comp hsize))
  exact mapWithInput (unary_range' hq) (key.prod mass)

def ordinary (p : Context) : List Occurrence :=
  (List.range (innerLines p.1)).flatMap (fun l => ordinaryAt (p,l))

theorem ordinary_polytime :
    ComputableInPolyTime ordinary encContext (encList encOccurrence) := by
  have hc := fst encCounts encWeightedOuter
  exact flatMapWithInput (unary_range' hc.snd'.snd'.fst') ordinaryAt_polytime

abbrev Parameter := ℕ × Fraction
def encParameter : Parameter ↪ List Bool := encPair encUnary encFrac

def allParameters (q : ℕ) : List Parameter :=
  (List.range q).map (fun t => (t,unitMass q))

theorem allParameters_polytime :
    ComputableInPolyTime allParameters encUnary (encList encParameter) :=
  mapWithInput range ((snd encUnary encUnary).prod (unitMass_polytime.comp (fst encUnary encUnary)))

def nonzeroParameters (q : ℕ) : List Parameter :=
  (List.range (q-1)).map (fun t => (t+1,unitMass (2*(q-1))))

theorem nonzeroParameters_polytime :
    ComputableInPolyTime nonzeroParameters encUnary (encList encParameter) := by
  have h := unary_sub' (id' : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary) (const 1)
  have a := fst encUnary encUnary
  have b := snd encUnary encUnary
  exact mapWithInput (unary_range' h) ((unary_add' b (const 1)).prod
    (unitMass_polytime.comp (unary_mul' (const 2) (h.comp a))))

def pointedParameters (q : ℕ) : List Parameter := (0,unitMass 2) :: nonzeroParameters q

theorem pointedParameters_polytime :
    ComputableInPolyTime pointedParameters encUnary (encList encParameter) :=
  cons' (const (0,unitMass 2)) nonzeroParameters_polytime

def isPointed : Outer → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem isPointed_polytime : ComputableInPolyTime isPointed encOuter encBool := by
  unfold isPointed encOuter
  exact sumElim (const false) (const true)

def parameters (p : Context) : List Parameter :=
  if isPointed p.2.1 then pointedParameters (fieldSize p.1) else allParameters (fieldSize p.1)

theorem parameters_polytime : ComputableInPolyTime parameters encContext (encList encParameter) := by
  have h := fst encCounts encWeightedOuter
  have q := h.snd'.snd'.snd'.snd'
  exact (isPointed_polytime.comp (snd encCounts encWeightedOuter).fst').ite
    (pointedParameters_polytime.comp q) (allParameters_polytime.comp q)

abbrev Hidden := Option ℕ × Fraction
def encHidden : Hidden ↪ List Bool := encPair (encOption encUnary) encFrac

def hidden (q : ℕ) : List Hidden :=
  (none,unitMass 2) :: (nonzeroParameters q).map (fun p => (some p.1,p.2))

theorem hidden_polytime : ComputableInPolyTime hidden encUnary (encList encHidden) := by
  have hh : ComputableInPolyTime (fun p : Parameter => (some p.1,p.2)) encParameter encHidden := by
    have p := fst encUnary encFrac
    exact ((optionSome encUnary).comp p).prod (snd encUnary encFrac)
  exact cons' (const (none,unitMass 2)) ((ComputableInPolyTime.map hh).comp nonzeroParameters_polytime)

abbrev ProbeContext := (Context × Parameter) × ℕ
def encProbeContext : ProbeContext ↪ List Bool := encPair (encPair encContext encParameter) encUnary

def options (p : ProbeContext) : List Occurrence :=
  (hidden (fieldSize p.1.1.1)).map fun u =>
    ((p.1.1.2.1,.inr (p.1.2.1,p.2,u.1)),mul
      (mul (mul p.1.1.2.2 p.1.2.2) (unitMass (2*innerPoints p.1.1.1))) u.2)

theorem options_polytime : ComputableInPolyTime options encProbeContext (encList encOccurrence) := by
  have h := fst (encPair encContext encParameter) encUnary
  have hq := h.fst'.fst'.snd'.snd'.snd'.snd'
  have a := fst encProbeContext encHidden
  have u := snd encProbeContext encHidden
  have z := a.snd'
  have t := a.fst'.snd'.fst'
  have j := a.fst'.fst'.snd'.fst'
  have c := a.fst'.fst'.fst'
  have hj := a.fst'.fst'.snd'.snd'
  have ht := a.fst'.snd'.snd'
  have hz := unitMass_polytime.comp (unary_mul' (const 2) c.snd'.snd'.snd'.fst')
  have hm := mul_polytime.comp ((mul_polytime.comp ((mul_polytime.comp (hj.prod ht)).prod hz)).prod u.snd')
  have hl := (sumInr (encPair encUnary encUnary) (encPair encUnary (encPair encUnary (encOption encUnary)))).comp
    (t.prod (z.prod u.fst'))
  exact mapWithInput (hidden_polytime.comp hq) ((j.prod hl).prod hm)

def probeAt (p : Context × Parameter) : List Occurrence :=
  (List.range (innerPoints p.1.1)).flatMap (fun z => options (p,z))

theorem probeAt_polytime :
    ComputableInPolyTime probeAt (encPair encContext encParameter) (encList encOccurrence) := by
  have h := fst encContext encParameter
  exact flatMapWithInput (unary_range' h.fst'.snd'.snd'.snd'.fst') options_polytime

def probe (p : Context) : List Occurrence :=
  (parameters p).flatMap (fun t => probeAt (p,t))

theorem probe_polytime : ComputableInPolyTime probe encContext (encList encOccurrence) :=
  flatMapWithInput parameters_polytime probeAt_polytime

def atOuter (p : Context) : List Occurrence := ordinary p ++ probe p

theorem atOuter_polytime :
    ComputableInPolyTime atOuter encContext (encList encOccurrence) :=
  listAppend' ordinary_polytime probe_polytime

def draws (p : Input) : List Occurrence := (outer p).flatMap (fun j => atOuter (p.1,j))

theorem draws_polytime : ComputableInPolyTime draws encInput (encList encOccurrence) := by
  have h := fst encInput encWeightedOuter
  have j := snd encInput encWeightedOuter
  exact flatMapWithInput outer_polytime (atOuter_polytime.comp (h.fst'.prod j))

/-- Exact per-occurrence branch mass, without rational normalization
or a common denominator over the generated list. -/
theorem proof_draw_value (p : Context × ℕ) :
    value (mul p.1.2.2 (unitMass (2*innerLines p.1.1*fieldSize p.1.1))) =
      value p.1.2.2 * ((1 : ℚ) / ((2*innerLines p.1.1*fieldSize p.1.1 : ℕ) : ℚ)) := by
  rw [mul_exact]
  rfl

theorem probe_draw_value (p : ProbeContext) (u : Hidden) :
    value (mul (mul (mul p.1.1.2.2 p.1.2.2) (unitMass (2*innerPoints p.1.1.1))) u.2) =
      value p.1.1.2.2 * value p.1.2.2 * ((1 : ℚ) / ((2*innerPoints p.1.1.1 : ℕ) : ℚ)) * value u.2 := by
  rw [mul_exact, mul_exact, mul_exact]
  rfl

end HaltingLCS.NativeCVYDrawOccurrences

#print axioms HaltingLCS.NativeCVYDrawOccurrences.draws_polytime
#print axioms HaltingLCS.NativeCVYDrawOccurrences.proof_draw_value
#print axioms HaltingLCS.NativeCVYDrawOccurrences.probe_draw_value
