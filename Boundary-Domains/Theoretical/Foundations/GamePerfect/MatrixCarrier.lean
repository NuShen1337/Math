import Theoretical.Foundations.Saturation.QuestionScore
import Theoretical.Foundations.Corners.CornerRead
import Theoretical.Foundations.RankObstruction.Integral

/-! # The range of the vectorized bipartite state -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem carrier_basis (ht : T ≠ 0) :
    ∃ k, 0 < k ∧ ∃ (U : Block ℂ d k) (B : Square d),
      Uᴴ*U = 1 ∧ U*Uᴴ*T = T ∧ T*B = U*Uᴴ := by
  obtain ⟨E,hE,he⟩ := projection_onto T.mulVecLin.range
  have hr : E.rank = T.rank := by rw [rank,he]; rfl
  obtain ⟨U,hu,hU⟩ := hE.basis
  obtain ⟨B,hB⟩ := range_factor he.le
  refine ⟨E.rank,hr.symm ▸ positive_rank_of_ne_zero ht,U,B,hu,?_,hB.trans hU.symm⟩
  rw [hU]
  exact hE.mul_eq_of_range he.ge

variable {U : Block ℂ d k}

theorem state_factor (hu : Uᴴ*U = 1) (hb : T*B = U*Uᴴ) : T*(B*U) = U := by
  rw [← Matrix.mul_assoc,hb,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem preserve_columns (hu : Uᴴ*U = 1) (ht : U*Uᴴ*T = T)
    (hb : T*B = U*Uᴴ) (hp : P*T = T*Pᵀ) :
    U*Uᴴ*(P*U) = P*U := by
  have hf := state_factor hu hb
  calc
    _ = U*Uᴴ*(P*(T*(B*U))) := by rw [hf]
    _ = P*(T*(B*U)) := by
      rw [← Matrix.mul_assoc P,hp,Matrix.mul_assoc T,← Matrix.mul_assoc (U*Uᴴ),ht]
    _ = P*U := by rw [hf]

theorem preserves_product (hs : U*Uᴴ*(Q*U) = Q*U) (P : Square d) :
    Uᴴ*P*U * (Uᴴ*Q*U) = Uᴴ*(P*Q)*U := by
  rw [Matrix.mul_assoc Uᴴ Q,Matrix.mul_assoc (Uᴴ*P),← Matrix.mul_assoc U,hs,
    ← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ P]

end BoundaryDomains.Saturation
