import Theoretical.Bounds.EdgeValue.PositiveFactors

/-! # Logarithmic bound summed on the eigenvalue support -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem exponential_bound (u : ℝ) (hx : 0 < x) :
    1+u ≤ -Real.log x + Real.exp u*x := by
  have hv := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos u) hx)
  rw [Real.log_mul (Real.exp_pos u).ne' hx.ne',Real.log_exp] at hv
  linarith

theorem sum_exponential (u : ℝ) (hp : P.PosSemidef) :
    (1+u)*(P.rank : ℝ) ≤ -Real.log (tailValue P).re + Real.exp u*P.trace.re := by
  let e := hp.isHermitian.eigenvalues
  let T := univ.filter fun i => e i ≠ 0
  have h : ∑ _i ∈ T, (1+u) ≤ ∑ i ∈ T, (-Real.log (e i)+Real.exp u*e i) :=
    sum_le_sum fun i hi => exponential_bound u (positive_eigenvalue hp i hi)
  rw [sum_const,nsmul_eq_mul,mul_comm, sum_add_distrib, sum_neg_distrib,← Finset.mul_sum] at h
  rw [support_size hp.isHermitian,principal_product hp.isHermitian,Complex.ofReal_re,
    Real.log_prod (fun i hi => (positive_eigenvalue hp i hi).ne'),← supported_trace hp.isHermitian]
  exact h

theorem normalized_exponential (u : ℝ) (hp : P.PosSemidef) :
    (1+u)*rankValue P ≤ -Real.log (tailValue P).re / d + Real.exp u*mass P := by
  rw [rankValue,mass,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (sum_exponential u hp) (by positivity)

end BoundaryDomains.Bounds.Capacity
