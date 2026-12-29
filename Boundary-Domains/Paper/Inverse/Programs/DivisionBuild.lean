import Theoretical.Inverse.Division.CycleTuple
import Paper.Inverse.Programs.DivisionRead

/-! # Building the divided list at the multiplied order -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}

theorem compression_count {U : Block ℂ m d} (hu : Uᴴ*U = 1) (B : Square m) (ht : 0 ≤ t) :
    badCount (Uᴴ*B*U) t ≤ badCount B t := by
  obtain ⟨C,hc,hr⟩ := spectral_cut B ht
  refine (badCount_le_rank (B := Uᴴ*C*U) ?_).trans
    ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr))
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact (frame_squeeze hu _).trans hc

theorem embedding_count {U : Block ℂ m d} (hu : Uᴴ*U = 1) (B : Square d) (ht : 0 ≤ t) :
    badCount (U*B*Uᴴ) t = badCount B t := by
  refine le_antisymm (badCount_isometry hu B ht) ?_
  have h := compression_count hu (U*B*Uᴴ) ht
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
    Matrix.mul_one] at h

variable [Fintype V] [DecidableEq V] [Fintype J]

/-- The new list has exactly the old integer numerator. Only the
physical dimension changes. -/
theorem cycle_cost (L : J → Expr V) (m : ℕ) [NeZero m] (X : Table V d) (ht : 0 ≤ t) :
    numerator (divide L m) (2*t) (cyclicTuple m X) = numerator L t X := by
  have hz : badCount (0 : Square (d*m)) (2*t) = 0 :=
    badCount_zero (by rw [norm_zero]; positivity)
  rw [divided_cost]
  simp only [cycle_cover_zero,cycle_crossing_zero,cycle_marked_test,
    hz,mul_zero,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← show ‖(2:ℂ)‖ = 2 by norm_num,
    badCount_scalar _ (by norm_num : (2:ℂ) ≠ 0) ht,embedding_count (slot_self _ _) _ ht]

theorem price_divided_build (F : Coeff) (L : J → Expr V) (d : ℕ) (hm : 0 < m) (ht : 0 ≤ t) :
    price F (divide L m) (m*d) (2*t) ≤ price F L d t / m := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨X,hx,h⟩ := price_attained F L d t
  rw [Nat.mul_comm m d,← h,div_div]
  have h₁ := price_le (divide L m) (2*t) (hx.cyclic m)
  rw [cycle_cost _ _ _ ht,Nat.cast_mul] at h₁
  exact h₁

end BoundaryDomains.Program
