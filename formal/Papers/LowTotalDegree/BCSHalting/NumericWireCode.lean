module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion
public import Papers.LowTotalDegree.BCSHalting.VerifierWireFormat

/-! Numeric wire row format and the exact, order-preserving positivity test. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericWireCode

open Primrec Encodable PrimitiveGaussianCodes VerifierWireFormat

abbrev RowCode := ℕ × ℕ × ℕ × Bool × RatCode

def realize (r : RowCode) : WireRow := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, ratValue r.2.2.2.2⟩

def positive (r : RowCode) : Bool := decide (r.2.2.2.2.2.1 < r.2.2.2.2.1)

theorem positive_rec : Primrec positive := by
  have hm : Primrec (fun p : RowCode => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact (nat_lt.comp (fst.comp (snd.comp hm)) (fst.comp hm)).decide

theorem positive_exact (r : RowCode) : positive r = decide (0 < (realize r).mass) := by
  have hd : (0 : ℚ) < (denominator r.2.2.2.2 : ℚ) := by
    unfold denominator
    positivity
  apply Bool.eq_iff_iff.mpr
  simp only [positive, decide_eq_true_eq, realize, ratValue, div_pos_iff_of_pos_right hd, sub_pos]
  exact_mod_cast (Iff.rfl : r.2.2.2.2.2.1 < r.2.2.2.2.1 ↔ r.2.2.2.2.2.1 < r.2.2.2.2.1)


theorem map_positive_filter (r : List RowCode) :
    (r.filter positive).map realize = (r.map realize).filter (fun x => decide (0 < x.mass)) := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr (fun x _ => positive_exact x)

end Papers.LowTotalDegree.BCSHalting.NumericWireCode
