import Theoretical.Inverse.ClockAudit.ComparisonPowers

/-! # Decay of a rational reading and of the actual step taken -/

noncomputable section
namespace BoundaryDomains.Clock

open Filter Asymptotics
open scoped Topology

variable {p q : ℕ} {γ b C x y : ℝ}

theorem Trajectory.both_rates (a : Trajectory p q) (hq : 0 < q) (hp : q < p) :
    let γ := (p:ℝ)/q
    ((fun n => (a.ρ n:ℝ)) =Θ[atTop] (fun n : ℕ => ((n:ℝ)+1)^((-1:ℝ)/(γ-1)))) ∧
    (a.error =Θ[atTop] (fun n : ℕ => ((n:ℝ)+1)^((-1:ℝ)/exponent p q))) := by
  let γ := (p:ℝ)/q
  have hg : 1 < γ := (scale_bounds hq hp).1
  have hp' (i : ℕ) : 0 < (a.ρ i:ℝ) := by exact_mod_cast a.positive i
  have hr := a.power_theta hq hp
  have hx : (0 : ℕ → ℝ) ≤ᶠ[atTop] fun i => (a.ρ i:ℝ)^(1-γ) :=
    Eventually.of_forall fun i => (Real.rpow_pos_of_pos (hp' i) _).le
  have hv : (0 : ℕ → ℝ) ≤ᶠ[atTop] fun i : ℕ => (i:ℝ)+1 :=
    Eventually.of_forall fun i => by change 0 ≤ (i:ℝ)+1; positivity
  have hγ : 1-γ ≠ 0 := by linarith
  have he : (-1:ℝ)/(γ-1) = (1-γ)⁻¹ := by
    rw [show γ-1 = -(1-γ) by ring,neg_div_neg_eq,one_div]
  have hρ := hr.rpow (r:=(1-γ)⁻¹) hx hv
  have hi (n : ℕ) : ((a.ρ n:ℝ)^(1-γ))^((1-γ)⁻¹) = (a.ρ n:ℝ) := by
    rw [← Real.rpow_mul (hp' n).le,mul_inv_cancel₀ hγ,Real.rpow_one]
  change (fun n => ((a.ρ n:ℝ)^(1-γ))^((1-γ)⁻¹)) =Θ[atTop] _ at hρ
  simp only [hi] at hρ
  refine ⟨?_,?_⟩
  · change _ =Θ[atTop] fun n : ℕ => ((n:ℝ)+1)^((-1:ℝ)/(γ-1))
    rw [he]
    exact hρ
  have hρ' : (0 : ℕ → ℝ) ≤ᶠ[atTop] fun i => (a.ρ i:ℝ) :=
    Eventually.of_forall fun i => (hp' i).le
  have hd := hρ.rpow (r:=γ) hρ' (Eventually.of_forall fun i =>
    (Real.rpow_pos_of_pos (by positivity : (0:ℝ)<(i:ℝ)+1) _).le)
  have hc : a.error =Θ[atTop] fun n => (a.ρ n:ℝ)^γ :=
    between_scales (C:=scale p q) (clock_constants hq hp.le).1
      (fun n => (Real.rpow_pos_of_pos (hp' n) _).le) (fun n => (a.decrease hq hp.le n).2)
  have hmul : (1-γ)⁻¹*γ = (-1:ℝ)/exponent p q := by
    change _ = (-1:ℝ)/(1-γ⁻¹)
    have hn : γ ≠ 0 := by linarith
    have hi : 1-γ⁻¹ = (γ-1)/γ := by rw [sub_div,div_self hn,one_div]
    rw [hi,div_div_eq_mul_div,← div_eq_inv_mul,show γ-1 = -(1-γ) by ring]
    rw [neg_mul,one_mul,neg_div_neg_eq]
  have hz (n : ℕ) : (((n:ℝ)+1)^((1-γ)⁻¹))^γ = ((n:ℝ)+1)^((-1:ℝ)/exponent p q) := by
    rw [← Real.rpow_mul (by positivity),hmul]
  simpa only [hz] using hc.trans hd

end BoundaryDomains.Clock
