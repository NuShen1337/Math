import Theoretical.Bounds.MarkedErrors.RealHilbertBound

/-! # Constant rectangular matrices attain the entrywise error factor -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {k l : ℕ} {r : V → ℕ}

theorem constant_norm (m n : ℕ) (b : ℝ) :
    ‖(Matrix.of fun (_ : Fin m) (_ : Fin n) => b)‖ =
      Real.sqrt ((m:ℝ)*n) * |b| := by
  let X : Block ℝ m n := Matrix.of fun _ _ => b
  refine le_antisymm (entry_estimate (abs_nonneg b) (fun i j => le_refl _)) ?_
  by_cases hn : n = 0
  · subst n
    simp
  have hz : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => 1)
  have hy : ‖y‖^2 = n := by simp [EuclideanSpace.norm_sq_eq,y]
  have hx : ‖WithLp.toLp 2 (X *ᵥ y.ofLp)‖^2 = (m:ℝ)*(n*b)^2 := by
    simp [EuclideanSpace.norm_sq_eq,X,y,mulVec,dotProduct,Real.norm_eq_abs,mul_pow]
  have he := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec X y) 2
  change ‖WithLp.toLp 2 (X *ᵥ y.ofLp)‖^2 ≤ (‖X‖*‖y‖)^2 at he
  rw [hx,mul_pow ‖X‖,hy] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hz
  rw [mul_pow,sq_abs,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ he
  exact le_of_eq (by ring)

end BoundaryDomains.Bounds.Anchor
