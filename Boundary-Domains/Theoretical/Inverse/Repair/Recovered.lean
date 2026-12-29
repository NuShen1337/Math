import Theoretical.Inverse.Repair.Leakage

/-! # The recovered projections are orthogonal and have the original ranks -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

variable (hp : ∀ i, IsProjection (P i))
    (hu : ∀ i, standard d 0 * backed P V₀ i = V₀.val * liftAxis P i)
include hp hu

theorem backed_self (i : Axis) : (backed P V₀ i)ᴴ * backed P V₀ i = P i := by
  rw [backed_gram hp hu,ite_eq_left rfl]

theorem backed_bound (i : Axis) : ‖backed P V₀ i‖ ≤ 1 := by
  have hh := (hp i).norm_le_one
  rw [← backed_self hp hu,l2_opNorm_conjTranspose_mul_self] at hh
  nlinarith [norm_nonneg (backed P V₀ i)]

theorem corrected_clique : Clique (corrected P V₀) := by
  constructor
  · intro i
    rw [corrected,plane]
    constructor
    · rw [conjTranspose_mul,conjTranspose_conjTranspose]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (backed P V₀ i)ᴴ,backed_self hp hu,
        ← Matrix.mul_assoc,backed_support hp]
  · intro i j hn
    rw [corrected,corrected,plane,plane,Matrix.mul_assoc,← Matrix.mul_assoc (backed P V₀ i)ᴴ,
      backed_gram hp hu,ite_eq_right hn,Matrix.zero_mul,Matrix.mul_zero]

theorem corrected_rank (i : Axis) : (corrected P V₀ i).rank = (P i).rank := by
  rw [corrected,plane,rank_self_mul_conjTranspose,← rank_conjTranspose_mul_self,backed_self hp hu]

theorem corrected_total : totalRank (corrected P V₀) = totalRank P := by
  simp only [totalRank,corrected_rank hp hu]

end BoundaryDomains.Compiler
