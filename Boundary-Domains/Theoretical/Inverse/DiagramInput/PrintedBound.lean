import Theoretical.Inverse.DiagramInput.RowCost

/-! # The uniform exponential allowance dominates the polynomial count -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem two_count (t : ℕ) : t + (1:ℝ) ≤ 2^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    push_cast
    rw [pow_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) t]

theorem printable_charge (t : ℕ) : 20 * ((t:ℝ)+1)^3 ≤ 64^(t+1) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (two_count t) 3) (by norm_num))
  rw [← pow_mul,mul_comm t,pow_mul,pow_succ' (64:ℝ)]
  gcongr <;> norm_num

theorem graph_charge (hn : n ≤ t+1) (hy : 0 ≤ y) :
    ((n:ℝ)+1)*(n*y+n*y+(n*n:ℕ)*y) ≤ 64^(t+1)*y := by
  have h : (n:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast hn
  push_cast
  rw [← add_mul,← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (printable_charge t)) hy
  apply le_trans (b:=((t:ℝ)+1+1)*(t+1+(t+1)+(t+1)*(t+1))) (by gcongr)
  nlinarith [show (0:ℝ) ≤ (t:ℝ)^3 by positivity]

end BoundaryDomains.Controller
