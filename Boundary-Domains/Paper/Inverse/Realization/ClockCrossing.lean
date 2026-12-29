import Paper.Inverse.Realization.ClockPath
import Theoretical.Inverse.Clocks.WindowScale

/-! # The neutral clock requires exponential order in the inverse tolerance -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem spectral_crossing (hd : 0 < d) (hq : 0 < q) (hp : q < p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (W : unitary (Square (d+d))) {t : ℝ} (ht : 0 < t)
    (hw : t ≤ stepSize p * (1/4:ℝ)^((p:ℝ)/q))
    (h : ‖blockError p q R H W‖ ≤ t) :
    let γ := (p:ℝ)/q
    let α := 1-γ⁻¹
    let c := (stepSize p)^α * Real.log 2 / (scale p q * 4^γ + stepSize p)
    0 < c ∧ c*t^(-α) ≤ Real.log d := by
  obtain ⟨r,h₀,h₁,hrange,hs⟩ := matrix_path hd hq hp hr hr' hh hh' W h
  obtain ⟨hg,hc,hc'⟩ := scale_bounds hq hp
  have hb : 0 < stepSize p := (clock_constants hq hp.le).1
  have hb' : stepSize p ≤ 1/32 := (clock_constants hq hp.le).2.1
  obtain ⟨u,hu,he,htu,htop,he'⟩ :=
    crossing_scale hg hb (by linarith) ht hw
  have hend : r (Nat.log 2 d) ≤ u := by
    rw [he] at h₁
    exact (Real.rpow_le_rpow_iff (hrange _).1 hu.le (by linarith : 0 < (p:ℝ)/q)).mp
      (le_of_mul_le_mul_left h₁ hb)
  have htop' := htop.trans h₀
  rw [he] at htu hs
  have hcros := crossing_power r (Nat.log 2 d) hg hc.le hc' hb hu htu htop' hend
    (fun j _ => hrange j) hs
  rw [he'] at hcros
  have hlog := count_to_log hd hcros
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity,le_trans (le_of_eq ?_) hlog⟩
  ring

end BoundaryDomains.Clock
