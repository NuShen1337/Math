import Theoretical.Foundations.FiniteDecision.ExpressionCode
import Mathlib.Data.Rat.Lemmas

/-! # Bit bounds for the rational threshold -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem binary_size (n : ℕ) : (binary n).length = n.size + 1 + n.size := by
  simp only [binary,fieldCode,List.length_append,List.length_ofFn,unit_length]

theorem size_bound (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem ratio_numerator (n : ℕ) : ((n:ℚ)/11).num.natAbs ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  change ((n:ℚ)/(11:ℕ)).num.natAbs ≤ n
  rw [Rat.natCast_div_eq_divInt]
  have hd := Rat.num_dvd (n:ℤ) (by decide : (11:ℤ) ≠ 0)
  have hu := Int.natAbs_dvd_natAbs.mpr hd
  simpa using Nat.le_of_dvd (by simpa using Nat.pos_of_ne_zero hn) hu

theorem ratio_denominator (n : ℕ) : ((n:ℚ)/11).den ≤ 11 := by
  change ((n:ℚ)/(11:ℕ)).den ≤ 11
  rw [Rat.natCast_div_eq_divInt]
  have hu := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n 11)
  simpa using Nat.le_of_dvd (by decide : 0 < (11:ℤ).natAbs) hu

theorem ratio_width (n : ℕ) : literalSize ((n:ℚ)/11) ≤ 2*n+25 := by
  have h := ratio_numerator n
  have hd := ratio_denominator n
  generalize (n:ℚ)/11 = q at *
  simp only [literalSize,ratCode,List.length_append,binary_size]
  have ha := size_bound q.num.toNat
  have hb := size_bound (-q.num).toNat
  have hc := size_bound q.den
  omega

end BoundaryDomains.FiniteTest
