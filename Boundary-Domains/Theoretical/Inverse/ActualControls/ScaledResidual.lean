import Theoretical.Inverse.Axes.Retained

/-! # The last edge has the product of both normalization factors -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}

theorem normalized_edge {A B : Block ℂ d m} {M : Square m} {c : ℂ}
    (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) (hx : Bᴴ*A = c • M) (hz : 0 ≤ z) :
    ∃ P : Square d, IsProjection P ∧ plane A * P = P ∧ ‖plane B * P‖ ≤ ‖c‖ * z ∧
      P.rank + badCount M z = m := by
  obtain ⟨E,he,hm,hr⟩ := retain M hz
  obtain ⟨hp,hp',he'⟩ := compress_projection ha he
  refine ⟨_,hp,he',?_,by rwa [hp']⟩
  have hs : plane B * (A*E*Aᴴ) = B*(c • (M*E))*Aᴴ := by
    rw [← Matrix.smul_mul,← hx]
    simp only [plane,Matrix.mul_assoc]
  rw [hs]
  apply (two_isometries hb ha).trans
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)

end BoundaryDomains.Compiler
