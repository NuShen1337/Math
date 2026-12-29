import Paper.Foundations.Padded.ConstantWindow

/-! # Near and exact tests under padding -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V] {e : ℕ}

theorem Constant.remove_near (c : Constant X m (Effective.Halt e)) (hh : Effective.Halt e) (p : ℕ)
    (hd : 0 < d) (hz : 0 ≤ z) (hn : 4*((baseSize X m:ℝ)+p)*z ≤ 1)
    (hr : capValue m (Effective.Halt e) - 1 ≤ optimum .complex (padded X m p).Adj d z) :
    8*(m:ℝ)-2 ≤ optimum .complex (base X m).Adj d (1/(4*(baseSize X m:ℝ))) := by
  have hs : 0 < 4*(baseSize X m:ℝ) := by
    have := c.base_pos
    positivity
  have hp := (padding_fraction hz hn).1
  have ht : z ≤ 1/(4*(baseSize X m:ℝ)) := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hz]
  refine le_trans ?_ (optimum_mono _ _ d hz ht)
  have hu := remove_padding X m hd hz (show (p:ℝ)*z < 1 by linarith)
  simp only [capValue,hh,↓reduceIte] at hr
  linarith

theorem Constant.base_signal (c : Constant X m (Effective.Halt e)) (hd : 0 < d)
    (hr : 8*(m:ℝ)-2 ≤ optimum .complex (base X m).Adj d (1/(4*(baseSize X m:ℝ)))) :
    Effective.Halt e := by
  have hs : 0 < 4*(baseSize X m:ℝ) := by
    have := c.base_pos
    positivity
  have h0 := div_nonneg one_pos.le hs.le
  have ht := c.base_cap h0 (by rw [mul_one_div,div_self hs.ne'])
  have hm := hr.trans ((optimum_le_envelope _ _ hd h0).trans ht)
  by_contra hh
  simp only [capValue,hh,↓reduceIte] at hm
  linarith

theorem Constant.padded_signal (c : Constant X m (Effective.Halt e)) (p : ℕ)
    (hd : 0 < d) (hz : 0 ≤ z) (hn : 4*((baseSize X m:ℝ)+p)*z ≤ 1)
    (hr : capValue m (Effective.Halt e) - 1 ≤ optimum .complex (padded X m p).Adj d z) :
    Effective.Halt e ↔ 8*(m:ℝ)-2 ≤ optimum .complex (padded X m p).Adj d z := by
  have hm := (optimum_le_envelope _ _ hd hz).trans (c.padded_cap p hz hn)
  constructor
  · intro hh
    simp only [capValue,hh,↓reduceIte] at hr
    linarith
  · intro hs
    by_contra hh
    simp only [capValue,hh,↓reduceIte] at hm
    linarith

end BoundaryDomains.Saturation
