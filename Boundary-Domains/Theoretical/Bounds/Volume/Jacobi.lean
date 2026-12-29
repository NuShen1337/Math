import Theoretical.Bounds.Volume.ProductDerivative

/-! # Jacobi's formula for real-parameter paths of complex matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Equiv

variable {A : ℝ → Square d} {H : Square d} {t : ℝ}

theorem det_at_one (h : HasDerivAt A H t) (he : A t = 1) :
    HasDerivAt (fun s => (A s).det) H.trace t := by
  have hd := HasDerivAt.fun_sum (u := univ)
    (A := fun (σ : Perm (Fin d)) s => ((Perm.sign σ : ℤ) : ℂ) * ∏ i, A s (σ i) i)
    (A' := fun σ => if σ = 1 then H.trace else 0) (fun σ _ => perm_deriv h he σ)
  simpa only [Matrix.det_apply',sum_ite_eq',mem_univ,ite_true] using hd

theorem jacobi (h : HasDerivAt A H t) (hu : IsUnit (A t).det) :
    HasDerivAt (fun s => (A s).det) ((A t).det * ((A t)⁻¹ * H).trace) t := by
  have hd := det_at_one (h.const_mul (A t)⁻¹) ((A t).nonsing_inv_mul hu)
  have he := hd.const_mul (A t).det
  simp only [← Matrix.det_mul,(A t).mul_nonsing_inv_cancel_left _ hu] at he
  exact he

end BoundaryDomains.Bounds.Flow
