import Statement.Foundations.WindowSearch.MarginData
import Theoretical.Foundations.Busy.BinarySize

/-! # Logarithmic code overhead for a fixed program with a binary parameter -/

noncomputable section
namespace BoundaryDomains.Effective

open FiniteTest
open scoped Classical

theorem parameter_length (c k : ℕ) :
    length (Nat.pair c k) ≤ 2 * max (length c) (length k) := by
  let L := max (length c) (length k)
  have hc : c < 2^L := length_le.mp (le_max_left _ _)
  have hk : k < 2^L := length_le.mp (le_max_right _ _)
  rw [length_le,mul_comm,pow_mul,Nat.pair]
  split
  · have h : (k+1)^2 ≤ (2^L)^2 := Nat.pow_le_pow_left hk 2
    change _ < (2^L)^2
    nlinarith
  · have h : (c+1)^2 ≤ (2^L)^2 := Nat.pow_le_pow_left hc 2
    change _ < (2^L)^2
    nlinarith

end BoundaryDomains.Effective
