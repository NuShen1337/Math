import Theoretical.Bounds.SchurBits.BitFormat

/-! # Clearing an exact rational coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem numerator_image {q : ℚ} {c : ℕ} (hd : q.den ∣ c) :
    (numerator c q : ℂ) = (c:ℂ) * (q:ℂ) := by
  have hd' : (q.den:ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hm : (↑(c/q.den):ℂ) * (q.den:ℂ) = (c:ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hq : (q:ℂ) = (q.num:ℂ)/(q.den:ℂ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  rw [numerator, Int.cast_mul,Int.cast_natCast,hq,← hm]
  field_simp

theorem numerator_bound {q : ℚ} {c L e : ℕ} (hq : width q ≤ L) (hc : c ≤ 2^e) :
    (numerator c q).natAbs ≤ 2^(L+e) := by
  rw [numerator,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul (width_le_iff.mp hq).1.le ((Nat.div_le_self _ _).trans hc)

theorem natAbs_real (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem complex_bound {a : ℤ} {L : ℕ} (ha : a.natAbs ≤ 2^L) :
    ‖(a:ℂ)‖ ≤ (2:ℝ)^L := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← natAbs_real]
  exact_mod_cast ha

end BoundaryDomains.Bounds.Schur
