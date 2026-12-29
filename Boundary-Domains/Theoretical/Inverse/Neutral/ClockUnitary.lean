import Theoretical.Inverse.Neutral.ClockForm
import Mathlib.Tactic.Module

/-! # Unitary mixing of the two copies -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem sum_diff (h : A ∈ unitary (Square d)) :
    (sumPart A)ᴴ * sumPart A + (diffPart A)ᴴ * diffPart A = 1 ∧
    (sumPart A)ᴴ * diffPart A + (diffPart A)ᴴ * sumPart A = 0 := by
  have h1 : Aᴴ * A = 1 := h.1
  have h2 : A * Aᴴ = 1 := h.2
  simp only [sumPart,diffPart,conjTranspose_smul,conjTranspose_add,conjTranspose_sub,
    conjTranspose_conjTranspose,star_div₀,star_one,star_ofNat,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,h1,h2]
  constructor <;> module

theorem turn_unitary (h : A ∈ unitary (Square d)) :
    turn A ∈ unitary (Square (d+d)) := by
  obtain ⟨hl,hr⟩ := sum_diff h
  have hh : star (turn A) * turn A = 1 := by
    rw [turn,quad_star,quad_product,hl,hr,add_comm ((diffPart A)ᴴ * sumPart A),
      add_comm ((diffPart A)ᴴ * diffPart A),hl,hr,quad_one]
  exact ⟨hh,mul_eq_one_comm.mp hh⟩

theorem rotate_unitary {X : Input d} (h : Feasible F X) :
    rotation X ∈ unitary (Square (d+d)) := by
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (pair_unitary (h 2).1 (h 3).1)
    (turn_unitary (h 6).1)) (pair_unitary (h 4).1 (h 5).1)

end BoundaryDomains.Clock
