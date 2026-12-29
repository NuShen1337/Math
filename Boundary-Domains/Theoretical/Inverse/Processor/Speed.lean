import Statement.Inverse.Processor.RunTerms
import Theoretical.Inverse.Pullback.PullScalar

/-! # How the maximum expression length controls propagation -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

theorem look_ahead (hk : 8 ≤ k) (hx : 0 ≤ x) (t : ℕ) :
    growth t*x ≤ (k:ℝ)^(t+1)*x := by
  have hh : (8:ℝ) ≤ k := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num) hh t).trans
    (pow_le_pow_right₀ (by linarith) (Nat.le_succ t))) hx

theorem pay_expense (hk : 8 ≤ k) (hx : 0 ≤ x) {e : Expr V} (he : expense e < k) (t : ℕ) :
    growth t*x+expense e*((k:ℝ)^(t+1)*x) ≤ (k:ℝ)^(t+2)*x := by
  have hu : 1+(expense e:ℝ) ≤ k := by exact_mod_cast (show 1+expense e ≤ k by omega)
  rw [pow_succ' _ (t+1),mul_assoc (k:ℝ)]
  refine le_trans (add_le_add (look_ahead hk hx t) le_rfl) ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

variable [Algebra ℂ R] {f : ℕ → Op V} {g : Core → R} {Z' : ℕ → Bus V → R}

theorem compare_formula (hk : 8 ≤ k) (hx : 0 ≤ x)
    {a b : V → R} {e : Expr V} (he : expense e < k)
    (ha : ∀ i, D.Close ((k:ℝ)^(t+1)*x) (a i) (b i))
    (hb : D.Close (growth t*x) A (value a e)) :
    D.Close ((k:ℝ)^(t+2)*x) A (value b e) :=
  (hb.trans (perturb ha (by positivity) e)).weak (pay_expense hk hx he t)

end BoundaryDomains.Controller
