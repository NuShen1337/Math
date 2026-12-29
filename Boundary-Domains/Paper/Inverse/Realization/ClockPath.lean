import Theoretical.Inverse.Clocks.ClockDyadic
import Theoretical.Inverse.Clocks.ClockScale
import Theoretical.Inverse.Orders.Rate

/-! # Exclusion of exact solutions of the clock equation -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem matrix_path (hd : 0 < d) (hq : 0 < q) (hp : q < p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (W : unitary (Square (d+d))) {t : ℝ} (h : ‖blockError p q R H W‖ ≤ t) :
    let l := Nat.log 2 d
    let γ := (p:ℝ)/q
    ∃ r : ℕ → ℝ, 1-t ≤ r 0 ∧ stepSize p * (r l)^γ ≤ t ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      ∀ j < l, r j - scale p q * (r j)^γ - t ≤ r (j+1) := by
  obtain ⟨hn,hf,hy,hs⟩ := ordered_estimates hq hp.le hr hr' hh hh'
  have hY := (hn.trans hf).posSemidef.isHermitian
  have hF := hn.posSemidef.isHermitian
  exact dyadic_path hd (values hY) (values hF) (value_window (hn.trans hf) hy)
    (hs hY hF) (block_comparison hY hn (hf.trans hy) hF W h)

theorem clock_obstruction (hd : 0 < d) (hq : 0 < q) (hp : q < p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (W : unitary (Square (d+d))) :
    blockError p q R H W ≠ 0 := by
  intro h
  obtain ⟨r,h₀,h₁,hu,hs⟩ :=
    matrix_path hd hq hp hr hr' hh hh' W (show ‖blockError p q R H W‖ ≤ 0 by rw [h,norm_zero])
  obtain ⟨hg,hc,hc'⟩ := scale_bounds hq hp
  have hb : 0 < stepSize p := (clock_constants hq hp.le).1
  simp only [sub_zero] at hs h₀
  have he := no_strict_crossing r (Nat.log 2 d) hg hc.le hc' (by linarith)
    (fun j _ => (hu j).2) hs
  exact (not_lt_of_ge h₁) (mul_pos hb (Real.rpow_pos_of_pos he _))

end BoundaryDomains.Clock
