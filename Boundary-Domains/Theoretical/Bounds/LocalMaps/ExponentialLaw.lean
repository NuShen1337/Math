import Statement.Bounds.LocalMaps.SelectionData

/-! # Finite Gibbs distributions and the cost of taking the largest score -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem exp_sum_pos [Nonempty E] (t : ℝ) (a : E → ℝ) : 0 < ∑ i, exp (t*a i) := by
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem gibbs_positive [Nonempty E] (t : ℝ) (a : E → ℝ) (e : E) : 0 < gibbs t a e := by
  exact div_pos (Real.exp_pos _) (exp_sum_pos t a)

theorem gibbs_total [Nonempty E] (t : ℝ) (a : E → ℝ) : ∑ e, gibbs t a e = 1 := by
  unfold gibbs
  rw [← Finset.sum_div,div_self (exp_sum_pos t a).ne']

theorem gibbs_peak [Nonempty E] (t : ℝ) (a : E → ℝ) (e : E) :
    t*a e ≤ t*(∑ i, gibbs t a i*a i) + Fintype.card E := by
  have he (i : E) : t*a e ≤ t*a i + 1/gibbs t a i := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < exp (t*a e)/exp (t*a i) by positivity)
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at hh
    have hj : exp (t*a e)/exp (t*a i) ≤ 1/gibbs t a i := by
      rw [gibbs,one_div,inv_div]
      exact div_le_div_of_nonneg_right (single_le_sum (fun i _ => (Real.exp_pos (t*a i)).le)
        (mem_univ e)) (Real.exp_pos _).le
    linarith
  have ht (i : E) : gibbs t a i*(t*a e) ≤ t*(gibbs t a i*a i)+1 := by
    have h := mul_le_mul_of_nonneg_left (he i) (gibbs_positive t a i).le
    rw [mul_add,mul_div_cancel₀ _ (gibbs_positive t a i).ne'] at h
    linarith
  have h := sum_le_sum (s:=univ) fun i _ => ht i
  simpa only [← Finset.sum_mul,gibbs_total,one_mul,sum_add_distrib,← Finset.mul_sum,
    sum_const,card_univ,nsmul_eq_mul,mul_one] using h

end BoundaryDomains.Bounds.Local
