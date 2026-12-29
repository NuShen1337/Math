import Statement.Inverse.Cubic.ThreadGraph

/-! # Passing from integer rank inequalities to real score inequalities -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

variable [Fintype V] [Fintype W] {L : Table V d} {M : Table W d}

theorem rank_to_score (hd : 0 < d) (h : totalRank M = totalRank L+k*d) :
    score M = score L+k := by
  have hn : (d:ℝ) ≠ 0 := by positivity
  simp only [score,h,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ hn]

theorem score_le_of_rank (hd : 0 < d) (h : totalRank M ≤ totalRank L+k*d) :
    score M ≤ score L+k := by
  have hn : (d:ℝ) ≠ 0 := by positivity
  have hh : (totalRank M:ℝ)/d ≤ (↑(totalRank L+k*d) : ℝ)/d :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  simpa only [score,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ hn] using hh

end BoundaryDomains.Cubic
