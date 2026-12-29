import Theoretical.Bounds.EdgeValue.PrincipalValue

/-! # Counting the support and summing exactly the retained eigenvalues -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem positive_eigenvalue (hp : P.PosSemidef) (i : Fin d)
    (hi : i ∈ univ.filter fun j => hp.isHermitian.eigenvalues j ≠ 0) :
    0 < hp.isHermitian.eigenvalues i := by
  exact lt_of_le_of_ne (hp.eigenvalues_nonneg i) (mem_filter.mp hi).2.symm

theorem tail_positive (hp : P.PosSemidef) : 0 < (tailValue P).re := by
  rw [principal_product hp.isHermitian,Complex.ofReal_re]
  exact prod_pos (positive_eigenvalue hp)

theorem supported_trace (hp : P.IsHermitian) :
    ∑ i ∈ univ.filter (fun i => hp.eigenvalues i ≠ 0), hp.eigenvalues i = P.trace.re := by
  rw [sum_filter,hp.trace_eq_sum_eigenvalues,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  by_cases hx : hp.eigenvalues i = 0 <;> simp [hx]

end BoundaryDomains.Bounds.Capacity
