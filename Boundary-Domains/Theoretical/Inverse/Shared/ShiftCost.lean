import Theoretical.Inverse.Shared.RootSlope

/-! # Moving a positive algebraic input into the matching interval -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem algebraic_shift (hx : 0 < x) (ha : IsAlgebraic ℚ x) :
    ∃ m k : ℕ, 0 < m ∧ 2 ≤ m*x-k ∧ m*x-k < 3 ∧ IsAlgebraic ℚ (m*x-k) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/x)
  have h₀ : 0 < m := by exact_mod_cast (show (0:ℝ) < m by exact (by positivity : (0:ℝ) < 2/x).trans hm)
  have h₂ : 2 ≤ m*x := ((div_lt_iff₀ hx).mp hm).le
  have h₃ : 2 ≤ ⌊m*x⌋₊ := (Nat.le_floor (by simpa using h₂ : ((2:ℕ):ℝ) ≤ m*x))
  let k := ⌊m*x⌋₊-2
  have hk : (k:ℝ) = ⌊m*x⌋₊ - (2:ℝ) := by simp [k,Nat.cast_sub h₃]
  refine ⟨m,k,h₀,?_,?_,?_⟩
  · linarith [Nat.floor_le (by positivity : 0 ≤ m*x)]
  · linarith [Nat.lt_floor_add_one (m*x)]
  · exact ((isAlgebraic_natCast (R := ℚ) (A := ℝ) m).mul ha).sub
      (isAlgebraic_natCast (R := ℚ) (A := ℝ) k)

end BoundaryDomains.Program
