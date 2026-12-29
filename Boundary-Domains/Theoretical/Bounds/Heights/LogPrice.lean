import Theoretical.Bounds.Heights.MovingSpectrum

/-! # The logarithmic price of moving eigenvalues -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

theorem neg_logs (a : Spectrum) :
    ∑ i, loss (a.value i) ≤ -log (pseudoDet a) + a.size / exp 1 := by
  have h (i : Fin a.size) :
      loss (a.value i) ≤ -log (if a.value i = 0 then 1 else a.value i) + a.value i / exp 1 := by
    by_cases h : a.value i = 0
    · simp [h,loss]
    · have hp := lt_of_le_of_ne (a.nonneg i) (Ne.symm h)
      rw [ite_eq_right h,loss]
      exact max_le (by linarith [log_over_e hp]) (le_add_of_nonneg_right (by positivity))
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  have he (i : Fin a.size) : (if a.value i = 0 then 1 else a.value i) ≠ 0 := by
    split <;> first | exact one_ne_zero | assumption
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_div,a.trace,
    pseudoDet,log_prod fun i _ => he i]

theorem priced_sum (a : Spectrum) (hs : 0 < s) (hs' : s < 1) :
    (∑ i, kernel s (a.value i)) * log (1/s) ≤
      (∑ i, if a.value i ≤ 0 then (1:ℝ) else 0) * log (1/s) +
        (-log (pseudoDet a) + a.size * ((1+1/log 2)/exp 1)) := by
  have hl := log_two
  have h (i : Fin a.size) :
      kernel s (a.value i) * log (1/s) ≤
        (if a.value i ≤ 0 then (1:ℝ) else 0) * log (1/s) +
          (loss (a.value i) + 1 / (exp 1 * log 2)) := by
    split
    · rename_i hx
      rw [le_antisymm hx (a.nonneg i),at_zero hs]
      exact le_add_of_nonneg_right (add_nonneg (le_max_left _ _) (by positivity))
    · rename_i hx
      rw [zero_mul,zero_add]
      exact scalar_bound (lt_of_not_ge hx) hs hs'
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  refine hu.trans ((add_le_add le_rfl (add_le_add (neg_logs a) le_rfl)).trans_eq ?_)
  ring

theorem priced (a : Spectrum) (hs : 0 < s) (hs' : s < 1)
    {W : ℝ} (hW : -log (pseudoDet a) ≤ W) :
    potential s a - cost s W a ≤ mass 0 a + ((1+1/log 2)/exp 1) / log (1/s) := by
  have ht : 0 < log (1/s) := log_pos ((one_lt_div hs).mpr hs')
  have hp := width_pos a
  unfold potential cost mass
  have h := priced_sum a hs hs'
  generalize (1+1/log 2)/exp 1 = c at *
  field_simp
  linarith

end BoundaryDomains.Bounds.LogPotential
