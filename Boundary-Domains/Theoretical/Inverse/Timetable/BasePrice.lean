import Theoretical.Inverse.Timetable.DiscountZero

/-! # Both endpoints of the interval for the common price -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable {u : ℕ → ℝ} {T : ℕ → ℕ}

theorem UnitStream.tariff_range (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s) (hs' : s<1) :
    2 ≤ tariff s T u ∧ tariff s T u < 3 := by
  constructor
  · rw [hu.tariff_eq h hs hs',le_add_iff_nonneg_right]
    exact tsum_nonneg (fun i => mul_nonneg (weight_nonneg _ _) ((hu.sparse T).compl i).1)
  · have ha : 0 ≤ proceeds s T u :=
      tsum_nonneg (fun i => mul_nonneg (weight_nonneg _ _) (hu i).1)
    have he : 1/(2-s^2)<1 := (div_lt_one (by nlinarith)).mpr (by nlinarith)
    unfold tariff
    linarith

theorem UnitStream.payout_nonneg (hu : UnitStream u) (s : ℝ) (T : ℕ → ℕ) (i : ℕ) :
    0 ≤ payout s T u i := mul_nonneg (weight_nonneg _ _) (hu i).1

theorem UnitStream.payout_shift (hu : UnitStream u) (h : StrictMono T) (hs : 0 < s)
    (hs' : s<1) (n : ℕ) :
    ∑ i ∈ range n, payout s T u i + ∑' j, payout s T u (j+n) = proceeds s T u := by
  exact (hu.payout_sum h hs hs').summable.sum_add_tsum_nat_add n

end BoundaryDomains.Controller
