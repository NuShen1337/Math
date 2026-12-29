import Theoretical.Bounds.Petersen.PairColumns
import Paper.Bounds.PortCounting.WeightedParameters

/-! # The number of ports and the exact transition in the tensor example -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset Worst Weighted
open scoped Matrix Classical

variable {q l : ℕ} {w : Fin (10^q) → Fin (10^q) → ℕ}

theorem order_witness (q l : ℕ) :
    ((l*5^q:ℕ):ℝ) = ((l*2^q:ℕ):ℝ)*((5:ℝ)/2)^q := by
  push_cast
  rw [div_pow,mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^q ≠ 0)]

theorem row_card (hq : 0 < q)
    (hw : ∀ i j, (w i j:ℝ) = tensor q i j - (if i = j then tensor q i i else 0))
    (i : Fin (10^q)) : (Weighted.row w i).card = 5^q - 2^q := by
  have h := copy_row tensor_sum hw i
  rw [tensor_diagonal] at h
  have h' : (copies w i).card + 2^q = 5^q := by
    exact_mod_cast (eq_sub_iff_add_eq.mp h)
  have hg : (2:ℕ)^q < 5^q := by gcongr; omega
  rw [row_count]
  omega

theorem port_order (hq : 0 < q)
    (hw : ∀ i j, (w i j:ℝ) = tensor q i j - (if i = j then tensor q i i else 0)) :
    Fintype.card ↥(labels w) = 10^q * (5^q - 2^q) := by
  rw [Fintype.card_coe,labels,card_sigma]
  simp [row_card hq hw]

theorem tensor_window_threshold (q : ℕ) {e : ℝ} (he : 0 < e) :
    window (((5:ℝ)/2)^q) e =
      if e ≤ ((2:ℝ)/5)^q then ((5:ℝ)/2)^q else 1/e := by
  have h : ((5:ℝ)/2)^q ≤ 1/e ↔ e ≤ ((2:ℝ)/5)^q := by
    rw [le_div_iff₀ he,show ((2:ℝ)/5)^q = 1/((5:ℝ)/2)^q by rw [one_div,← inv_pow,inv_div],
      le_div_iff₀ (by positivity),mul_comm]
  rw [window,ite_eq_right he.ne']
  split
  · next h' => exact min_eq_left (h.mpr h')
  · next h' => exact min_eq_right (le_of_not_ge (mt h.mp h'))

theorem precise_threshold (q : ℕ) {e : ℝ} (he : 0 ≤ e) :
    ((2^q:ℕ):ℝ)*window (((5:ℝ)/2)^q) e =
      if e ≤ ((2:ℝ)/5)^q then (5:ℝ)^q else ((2:ℝ)^q)/e := by
  have h : ((2^q:ℕ):ℝ)*((5:ℝ)/2)^q = (5:ℝ)^q := by
    simpa using (order_witness q 1).symm
  rcases he.eq_or_lt with rfl|hh
  · rw [window,ite_eq_left rfl,h,ite_eq_left (by positivity)]
  · rw [tensor_window_threshold q hh]
    split
    · exact h
    · rw [Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_one]

end BoundaryDomains.Bounds.Petersen
