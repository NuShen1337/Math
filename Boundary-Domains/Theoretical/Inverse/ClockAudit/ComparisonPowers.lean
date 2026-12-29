import Theoretical.Inverse.ClockAudit.OrbitProgress
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Passing two-sided bounds through a real power -/

noncomputable section
namespace BoundaryDomains.Clock

open Filter Asymptotics
open scoped Topology

variable {p q : ℕ} {γ b C x y : ℝ}

theorem between_scales {f g : ℕ → ℝ} (hb : 0 < b)
    (hg : ∀ n, 0 ≤ g n) (h : ∀ n, b*g n ≤ f n ∧ f n ≤ C*g n) :
    f =Θ[atTop] g := by
  have hf (n : ℕ) := (mul_nonneg hb.le (hg n)).trans (h n).1
  constructor
  · apply isBigO_iff.mpr
    refine ⟨C,Eventually.of_forall fun n => ?_⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf n),abs_of_nonneg (hg n)] using (h n).2
  · apply isBigO_iff.mpr
    refine ⟨b⁻¹,Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hf n),abs_of_nonneg (hg n),
      ← div_eq_inv_mul,le_div_iff₀ hb,mul_comm]
    exact (h n).1

theorem Trajectory.power_theta (a : Trajectory p q) (hq : 0 < q) (hp : q < p) :
    (fun n => (a.ρ n:ℝ)^(1-(p:ℝ)/q)) =Θ[atTop] (fun n : ℕ => (n:ℝ)+1) := by
  let γ := (p:ℝ)/q
  let C := scale p q
  let b := (γ-1)*stepSize p
  let u := (γ-1)*C*(1-C)^(-γ)
  have hb : 0 < b := mul_pos (sub_pos.mpr (scale_bounds hq hp).1)
    (clock_constants hq hp.le).1
  refine between_scales (b:=min 1 b) (C:=max 1 u) (by positivity) (fun _ => by positivity) ?_
  intro n
  obtain ⟨hl,hr⟩ := a.power_bounds hq hp n
  constructor
  · refine le_trans ?_ hl
    change min 1 b * ((n:ℝ)+1) ≤ 1+n*b
    linarith [min_le_left (1:ℝ) b,mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) b) (Nat.cast_nonneg n)]
  · refine le_trans hr ?_
    change 1+n*u ≤ max 1 u * ((n:ℝ)+1)
    linarith [le_max_left (1:ℝ) u,mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) u) (Nat.cast_nonneg n)]

end BoundaryDomains.Clock
