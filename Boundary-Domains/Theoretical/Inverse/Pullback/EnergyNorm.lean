import Theoretical.Inverse.Pullback.EnergyCore

/-! # Bounds for products and sums of left actions -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

theorem Bound.one (D : Scale R) : Bound D 1 1 :=
  ⟨zero_le_one,fun Y => by rw [one_mul,one_mul]⟩

theorem Bound.mul (h : Bound D a X) (g : Bound D b Y) : Bound D (a*b) (X*Y) := by
  refine ⟨mul_nonneg h.1 g.1,fun Z => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (g.2 _) h.1)

theorem Bound.iso (D : Scale R) (h : star X*X=1) : Bound D 1 X := by
  refine ⟨zero_le_one,fun Y => ?_⟩
  rw [energy,star_mul,mul_assoc,← mul_assoc (star X),h,one_mul,one_mul,energy]

variable [Algebra ℂ R]

theorem Bound.mono (m : Metric D) (h : Bound D a X) (g : a ≤ b) : Bound D b X :=
  ⟨h.1.trans g,fun Y => (h.2 Y).trans (mul_le_mul_of_nonneg_right g (m.pos Y))⟩

theorem Bound.scale (m : Metric D) (h : Bound D a X) (s : ℝ) :
    Bound D (s^2*a) ((s:ℂ) • X) := by
  refine ⟨mul_nonneg (sq_nonneg _) h.1,fun Y => ?_⟩
  rw [smul_mul_assoc,m.energy_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 _) (sq_nonneg _)

theorem Bound.add (m : Metric D) (h : Bound D a X) (g : Bound D b Y) :
    Bound D (2*(a+b)) (X+Y) := by
  refine ⟨mul_nonneg (by norm_num) (add_nonneg h.1 g.1),fun Z => ?_⟩
  rw [add_mul,mul_assoc,add_mul]
  exact (m.plus _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (h.2 _) (g.2 _)) (by norm_num))

omit [Algebra ℂ R] in
theorem Bound.neg (h : Bound D a X) : Bound D a (-X) := by
  refine ⟨h.1,fun Z => ?_⟩
  simpa only [energy,neg_mul,star_neg,neg_mul_neg,mul_neg,neg_neg] using h.2 Z

end BoundaryDomains.Controller
