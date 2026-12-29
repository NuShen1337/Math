import Theoretical.Bounds.Heights.ScalarLog

/-! # The log determinant and the distribution of small eigenvalues -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

theorem width_pos (a : Spectrum) : 0 < (a.size : ℝ) :=
  Nat.cast_pos.mpr a.positive

theorem difference (a : Spectrum) (hs : 0 < s) :
    potential s a = (log (determinant (2*s) a) - log (determinant s a)) /
      (a.size * log 2) := by
  have h (i : Fin a.size) (b : ℝ) (hb : 0 < b) : a.value i+b ≠ 0 :=
    (add_pos_of_nonneg_of_pos (a.nonneg i) hb).ne'
  simp only [potential,determinant,kernel,log_prod (fun i _ => h i (2*s) (by positivity)),
    log_prod (fun i _ => h i s hs),log_div (h _ (2*s) (by positivity)) (h _ s hs),
    ← Finset.sum_div,Finset.sum_sub_distrib]
  ring

theorem mass_range (t : ℝ) (a : Spectrum) : mass t a ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> simp) (width_pos a).le
  · refine (div_le_one (width_pos a)).mpr ?_
    calc
      _ ≤ ∑ _i : Fin a.size, (1:ℝ) := Finset.sum_le_sum fun _ _ => by split <;> simp
      _ = _ := by simp

theorem potential_range (hs : 0 < s) (a : Spectrum) :
    potential s a ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (between hs (a.nonneg i)).1)
      (width_pos a).le
  · refine (div_le_one (width_pos a)).mpr ?_
    calc
      _ ≤ ∑ _i : Fin a.size, (1:ℝ) := Finset.sum_le_sum fun i _ => (between hs (a.nonneg i)).2
      _ = _ := by simp

theorem sandwich (a : Spectrum) (hs : 0 < s) (ht : 0 ≤ t) :
    kernel s t * mass t a ≤ potential s a ∧
    potential s a ≤ mass t a + kernel s t := by
  unfold mass potential
  have h := width_pos a
  rw [← mul_div_assoc,Finset.mul_sum]
  constructor
  · apply div_le_div_of_nonneg_right _ h.le
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      exact (mul_one _).le.trans (decreasing hs (a.nonneg i) hi)
    · rw [mul_zero]
      exact (between hs (a.nonneg i)).1
  · have hu : ∑ i, kernel s (a.value i) ≤
        ∑ i, ((if a.value i ≤ t then (1:ℝ) else 0) + kernel s t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact (between hs (a.nonneg i)).2.trans (le_add_of_nonneg_right (between hs ht).1)
      · rename_i hi
        rw [zero_add]
        exact decreasing hs ht (le_of_not_ge hi)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hu
    refine (div_le_div_of_nonneg_right hu h.le).trans_eq ?_
    rw [add_div,mul_div_cancel_left₀ _ h.ne']

end BoundaryDomains.Bounds.LogPotential
