import Statement.Inverse.Pullback.EnergyData
import Theoretical.Inverse.Dimension.RankCalculus

/-! # Energy identities and scaling -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

theorem energy_one (D : Scale R) : energy D 1 = 1 := by
  rw [energy,star_one,mul_one,D.unit]

theorem energy_proj (D : Scale R) (h : IsStarProjection P) : energy D P = D.tr P := by
  rw [energy,sa h,sq h]

theorem energy_star (D : Scale R) (X : R) : energy D (star X) = energy D X := by
  rw [energy,star_star,D.cyclic,energy]

theorem energy_zero (D : Scale R) {A : R} (h : energy D A = 0) : A = 0 :=
  D.faithful _ h

variable [Algebra ℂ R]

theorem Metric.energy_scale (h : Metric D) (s : ℝ) (X : R) :
    energy D ((s:ℂ) • X) = s^2 * energy D X := by
  rw [energy,h.scalar,smul_mul_assoc,mul_smul_comm,h.real,h.real,energy,pow_two,mul_assoc]

theorem Metric.plus (h : Metric D) (X Y : R) :
    energy D (X + Y) ≤ 2 * (energy D X + energy D Y) := by
  have hv := h.pos (X-Y)
  simp only [energy,star_sub,star_add,sub_mul,mul_sub,add_mul,mul_add,map_add,map_sub] at hv ⊢
  linarith

theorem Metric.adjoint (h : Metric D) (X Y : R) :
    D.tr (star X*Y) = D.tr (star Y*X) := by
  rw [← h.adj (star X*Y),star_mul,star_star]

end BoundaryDomains.Controller
