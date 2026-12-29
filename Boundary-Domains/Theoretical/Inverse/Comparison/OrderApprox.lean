import Statement.Inverse.Comparison.SupportCutData
import Theoretical.Inverse.RankIdeal.LiftMatrix

/-! # Positive rational cuts distinguish nonnegative real numbers -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem select_multiple (hx : 0 ≤ x) (hxy : x < y) :
    ∃ m n : ℕ, (m:ℝ)*x < n ∧ (n:ℝ) < m*y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(y-x))
  have hp := sub_pos.mpr hxy
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  rw [div_lt_iff₀ hp] at hm
  exact ⟨m,⌊(m:ℝ)*x⌋₊ + 1,by simp only [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _,
    by push_cast; linarith [Nat.floor_le (mul_nonneg hm'.le hx)]⟩

theorem multiple_squeeze (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : ∀ m n : ℕ, (m:ℝ)*x ≤ n → (m:ℝ)*y ≤ n)
    (hl : ∀ m n : ℕ, (n:ℝ) ≤ m*x → (n:ℝ) ≤ m*y) : y=x := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨m,n,ha,hb⟩ := select_multiple hx h
    exact hb.not_ge (hu m n ha.le)
  · by_contra! h
    obtain ⟨m,n,ha,hb⟩ := select_multiple hy h
    exact ha.not_ge (hl m n hb.le)

theorem rk_nonnegative [Fintype I] [Fintype J] {D : Tower} (P : Matrix I J D.Space) :
    0 ≤ D.rk P := by
  obtain ⟨A,rfl⟩ := lift_matrix D P
  exact ge_of_tendsto (rk_limit A) (Eventually.of_forall fun i => (count_range A i).1)

end BoundaryDomains.RankRing
