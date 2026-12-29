import Theoretical.Inverse.Timetable.BasePrice

/-! # A tail estimate in the actual clock time and its dyadic consequence -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable {u : ℕ → ℝ} {T : ℕ → ℕ}

theorem time_step (h : StrictMono T) (n j : ℕ) : T n+j ≤ T (j+n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h (Nat.lt_succ_self _)))

theorem UnitStream.tail_ratio (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s)
    (hs' : s<1) (n : ℕ) :
    (∑' j, payout s T u (j+n)) ≤ ratio s ^ T n := by
  have ha := ratio_nonneg s
  have hb := (ratio_small hs hs').le
  have hc : ratio s ≤ 1 := by linarith
  have hp := (weight_sum hs hs').mul_left (ratio s ^ T n)
  refine le_trans (Summable.tsum_le_tsum ?_ (summable_nat_add_iff n |>.2
    (hu.payout_sum h hs hs').summable) hp.summable) ?_
  · intro j
    apply le_trans (mul_le_of_le_one_right (weight_nonneg s (T (j+n))) (hu _).2)
    unfold weightAt
    rw [← mul_div_assoc,← pow_add]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one ha hc (time_step h n j)) (by norm_num)
  · rw [hp.tsum_eq]
    apply mul_le_of_le_one_right (pow_nonneg ha _)
    exact (div_le_one (by nlinarith)).mpr (by nlinarith)

theorem UnitStream.tail_time (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s)
    (hs' : s<1) (hn : k ≤ T n) :
    (∑' j, payout s T u (j+n)) ≤ (1/2:ℝ)^k :=
  (hu.tail_ratio h hs hs' n).trans
    ((pow_le_pow_left₀ (ratio_nonneg _) (ratio_small hs hs').le _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn))

theorem UnitStream.tail_index (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s)
    (hs' : s<1) (n : ℕ) :
    (∑' j, payout s T u (j+n)) ≤ (1/2:ℝ)^n :=
  hu.tail_time h hs hs' (h.id_le n)

end BoundaryDomains.Controller
