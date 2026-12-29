import Theoretical.Bounds.KernelCut.CutRange
import Theoretical.Bounds.KernelCut.CutGram

/-! # Bilinear error between two retained ranges -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem cross_pair [Fintype I] {C D : I → Square s}
    (hc : ∀ i j, ‖(C i)ᴴ * D j‖ ≤ δ) (x y : I → Vec s) :
    ⟪∑ i, toEuclideanLin (C i) (x i),∑ j, toEuclideanLin (D j) (y j)⟫_ℝ ≤
      δ * ((∑ i, ‖x i‖) * (∑ j, ‖y j‖)) := by
  simp only [sum_inner,inner_sum,sum_mul,mul_sum]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  rw [move,← Cycle.apply_twice,mul_left_comm]
  exact (quadratic _ _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc _ _) (norm_nonneg _)) (norm_nonneg _))

theorem retained_pair [Fintype I] {C D : I → Square s}
    (hp : IsProjection P) (hq : IsProjection Q) (h : spread C * X = P) (g : spread D * Y = Q)
    (hx : ‖X‖ ≤ t) (hy : ‖Y‖ ≤ t) (hδ : 0 ≤ δ)
    (hc : ∀ i j, ‖(C i)ᴴ * D j‖ ≤ δ) (u v : Vec s) :
    ⟪toEuclideanLin P u,toEuclideanLin Q v⟫_ℝ ≤ δ * ((Fintype.card I : ℝ)*t*‖u‖*‖v‖) := by
  rw [expansion h,expansion g]
  exact (cross_pair hc _ _).trans (mul_le_mul_of_nonneg_left (lifted_pair hp hq h g hx hy u v) hδ)

theorem retained_norm [Fintype I] {C D : I → Square s}
    (hp : IsProjection P) (hq : IsProjection Q) (h : spread C * X = P) (g : spread D * Y = Q)
    (hx : ‖X‖ ≤ t) (hy : ‖Y‖ ≤ t) (hδ : 0 ≤ δ)
    (hc : ∀ i j, ‖(C i)ᴴ * D j‖ ≤ δ) :
    ‖P * Q‖ ≤ δ * (Fintype.card I : ℝ) * t := by
  have ht := (norm_nonneg X).trans hx
  apply bound (by positivity)
  intro v
  let u := toEuclideanLin (P*Q) v
  have he := retained_pair hp hq h g hx hy hδ hc u v
  rw [move,hp.hermitian,← Cycle.apply_twice] at he
  change ⟪u,u⟫_ℝ ≤ _ at he
  rw [real_inner_self_eq_norm_sq] at he
  change ‖u‖ ≤ _
  rcases (norm_nonneg u).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  · exact le_of_mul_le_mul_left (by linarith) hz

end BoundaryDomains.Bounds.Capacity
