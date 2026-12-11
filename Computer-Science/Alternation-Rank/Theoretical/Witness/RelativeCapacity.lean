import Theoretical.Witness.ClassicalWitnessAsymptotic
import Theoretical.Rank.RankDominates

namespace NPOracle.OracleDiagonal.Relative

open WitnessBatchPlan

/-- A layer chosen after seeing the clock beats every one-batch
plan of that width, including one direct test per outer step. -/
theorem sparse {q s : Nat} (big : 48 * (s*s + s + 1) ≤ 2^q) :
    let a : Nat := 2^q - 1
    let δ := min 1 ((a : ℝ) * (↑(s*s+s : Nat) : ℝ) / ((2^(4*q) : Nat) : ℝ))
    (balancedCapacity 1 s : ℝ) < (2 * (2/3 : ℝ) - 1 - 2 * δ) * (a + 1) := by
  let b := s*s+s
  let a : Nat := 2^q - 1
  have eq : a+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  have pos : 0 < (2^(4*q) : Nat) := Nat.two_pow_pos _
  have prod : 48 * (a*b) ≤ 2^(4*q) := by
    calc
      _ = a*(48*b) := by ring
      _ ≤ 2^q * 2^q := Nat.mul_le_mul (by omega) (by unfold b; omega)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 48 * ((a : ℝ) * b) ≤ ((2^(4*q) : Nat) : ℝ) := by exact_mod_cast prod
  have loss : min 1 ((a : ℝ) * b / ((2^(4*q) : Nat) : ℝ)) ≤ 1/48 := by
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((2^(4*q) : Nat) : ℝ))).mpr
    linarith
  have margin : (1/4 : ℝ) ≤ 2 * (2/3 : ℝ) - 1 -
      2 * min 1 ((a : ℝ)*b / ((2^(4*q) : Nat) : ℝ)) := by linarith
  have top : balancedCapacity 1 s ≤ s+1 := by
    simp [balancedCapacity,Nat.mod_one]
  have lt : 4 * balancedCapacity 1 s < a+1 := by omega
  have lt' : 4 * (balancedCapacity 1 s : ℝ) < (a : ℝ) + 1 := by exact_mod_cast lt
  exact lt_of_lt_of_le (by linarith only [lt'])
    (mul_le_mul_of_nonneg_right margin (show 0 ≤ (a : ℝ)+1 by positivity))

theorem fresh (p : Polynomial Nat) (floor : Nat) :
    ∃ q > floor, 48 * (p.eval q * p.eval q + p.eval q + 1) ≤ 2^q := by
  obtain ⟨N,h⟩ := NondeterministicTime.Diagonal.dominates (48 * (p*p+p+1))
  refine ⟨N+floor+1,by omega,?_⟩
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_one]
    using h (N+floor+1) (by omega)

end NPOracle.OracleDiagonal.Relative
