import Theoretical.Inverse.Pullback.EnergyNorm

/-! # Restricting energy to a support and its complement -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

theorem energy_cut (D : Scale R) (X : R) (h : IsStarProjection P) :
    energy D (X*P) = D.tr (star X*X*P) := by
  rw [energy,star_mul,sa h,mul_assoc,D.cyclic P,← mul_assoc,mul_assoc _ P,sq h]

theorem energy_split (D : Scale R) (X : R) (h : IsStarProjection P) :
    energy D (X*P)+energy D (X*(1-P)) = energy D X := by
  rw [energy_cut D X h,energy_cut D X h.one_sub,mul_sub,mul_one,map_sub,add_sub_cancel,energy]

variable [Algebra ℂ R]

theorem Metric.compare (m : Metric D) (h : D.Close x A B) (ha : Bound D a A) :
    energy D A ≤ energy D B+a*x := by
  let P := D.rs (A-B)
  have hp : IsStarProjection P := D.proj _
  have he : A*(1-P)=B*(1-P) := by rw [← sub_eq_zero,← sub_mul,cut_zero (D.fixed _)]
  have h₁ := ha.2 P
  rw [energy_proj D hp] at h₁
  have h₂ : D.tr P ≤ x := h
  rw [← energy_split D A hp,← energy_split D B hp,he]
  linarith only [m.pos (B*P),h₁,mul_le_mul_of_nonneg_left h₂ ha.1]

theorem Metric.missing (m : Metric D) (A : R) :
    1 - D.rk A ≤ energy D (1-A) := by
  have h := D.proj A
  rw [← energy_split D (1-A) h,sub_mul 1 A (1-D.rs A),cut_zero (D.fixed _),sub_zero,
    one_mul,energy_proj D h.one_sub,map_sub,D.unit,Scale.rk]
  exact le_add_of_nonneg_left (m.pos _)

end BoundaryDomains.Controller
