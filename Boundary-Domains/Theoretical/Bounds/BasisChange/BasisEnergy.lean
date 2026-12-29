import Statement.Bounds.BasisChange.EdgeRotation
import Theoretical.Bounds.Budget.CodeNorm

/-! # Frobenius energy under left and right unitary multiplication -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem rotated_energy (A : Block ℂ n m) {L : Square n} {J : Square m}
    (hl : Lᴴ*L = 1) (hj : J*Jᴴ = 1) : energy (L*A*J) = energy A := by
  unfold energy pair
  rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc Lᴴ,← Matrix.mul_assoc Lᴴ,hl,Matrix.one_mul,
    Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,hj,Matrix.mul_one]

theorem edge_energy [Fintype V] (X : EdgeSpace r) :
    ‖X‖^2 = ∑ i, ∑ j, energy (edgeBlock X i j) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,energy_entries,sum_comm]
  rfl

end BoundaryDomains.Bounds.Budget
