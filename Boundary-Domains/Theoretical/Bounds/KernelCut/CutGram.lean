import Theoretical.Bounds.KernelPacking.Covariance

/-! # Coefficient norm of a lift through the covariance matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem lifted_norm [Fintype I] {C : I → Square s} (hp : IsProjection P)
    (h : spread C * X = P) (hx : ‖X‖ ≤ t) (u : Vec s) :
    (∑ i, ‖toEuclideanLin (C i)ᴴ (toEuclideanLin X u)‖) ^ 2 ≤
      (Fintype.card I : ℝ) * t * ‖u‖ ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ))
    (fun i => ‖toEuclideanLin (C i)ᴴ (toEuclideanLin X u)‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  rw [← spread_self,← Cycle.apply_twice,h] at he
  rw [mul_assoc,pow_two ‖u‖,← mul_assoc t]
  exact he.trans (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul ((act _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (contract hp u)
      (norm_nonneg _) (mul_nonneg ((norm_nonneg X).trans hx) (norm_nonneg _)))) (by positivity))

theorem lifted_pair [Fintype I] {C D : I → Square s}
    (hp : IsProjection P) (hq : IsProjection Q) (h : spread C * X = P) (g : spread D * Y = Q)
    (hx : ‖X‖ ≤ t) (hy : ‖Y‖ ≤ t) (u v : Vec s) :
    (∑ i, ‖toEuclideanLin (C i)ᴴ (toEuclideanLin X u)‖) *
      (∑ j, ‖toEuclideanLin (D j)ᴴ (toEuclideanLin Y v)‖) ≤
      (Fintype.card I : ℝ)*t*‖u‖*‖v‖ := by
  have ht := (norm_nonneg X).trans hx
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul (lifted_norm hp h hx u) (lifted_norm hq g hy v)
    (sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end BoundaryDomains.Bounds.Capacity
