import Theoretical.Bounds.Budget.CodeInverse
import Theoretical.Bounds.Compression.Energy

/-! # The Frobenius norm in real coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

theorem norm_code_sq (h : Xᴴ = X) : ‖code d X‖^2 = energy X := by
  let f := fun i j => ((X i j).re+(X i j).im)^2
  have he : ∀ i j, f i j + f j i = 2 * ‖X i j‖^2 := by
    intro i j
    have hx : X j i = star (X i j) := (congrArg (fun A : Square d => A j i) h).symm
    unfold f
    rw [hx,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,energy_entries]
  simp only [Real.norm_eq_abs,sq_abs,code,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp]
  change (∑ i, ∑ j, f i j) = _
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => he i j

end BoundaryDomains.Bounds.Budget
