import Statement.Foundations.Attained.WordCodes

/-! # Comparing bounded binary words -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x y : ℕ}

theorem high_bits (hx : x < 2^n) (hy : y < 2^n) (hj : n ≤ k) :
    x.testBit k = y.testBit k := by
  have hu : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) hj
  rw [Nat.testBit_eq_false_of_lt (hx.trans_le hu),Nat.testBit_eq_false_of_lt (hy.trans_le hu)]

theorem digits_unique (hx : x < 2^n) (hy : y < 2^n) (he : digits n x = digits n y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have eq := congrFun he ⟨n-1-i,by omega⟩
    simpa only [digits,show n-1-(n-1-i) = i by omega] using eq
  · exact high_bits hx hy (le_of_not_gt hi)

theorem number_lt (hx : x < 2^n) (hy : y < 2^n)
    (h : toLex (digits n x) < toLex (digits n y)) : x < y := by
  obtain ⟨i,he,hi⟩ := h
  obtain ⟨ha,hb⟩ := Bool.lt_iff.mp hi
  refine Nat.lt_of_testBit (n-1-i.val) ha hb fun j hj => ?_
  by_cases hu : j < n
  · have eq := he ⟨n-1-j,by omega⟩ (show n-1-j < i.val by omega)
    change x.testBit (n-1-(n-1-j)) = y.testBit (n-1-(n-1-j)) at eq
    simpa only [show n-1-(n-1-j) = j by omega] using eq
  · exact high_bits hx hy (le_of_not_gt hu)

theorem digits_lt (hx : x < 2^n) (hy : y < 2^n) :
    toLex (digits n x) < toLex (digits n y) ↔ x < y := by
  refine ⟨number_lt hx hy,fun h => ?_⟩
  rcases lt_trichotomy (toLex (digits n x)) (toLex (digits n y)) with ha|he|hb
  · exact ha
  · exact (h.ne (digits_unique hx hy (congrArg ofLex he))).elim
  · exact (h.asymm (number_lt hy hx hb)).elim

end BoundaryDomains.Attained
