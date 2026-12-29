import Statement.Bounds.Anchors.MarkBlocks

/-! # Isometric multiplication preserves the full operator norm -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable {K : Type} [RCLike K] {X : Block K d k} {Y : Block K d l}

theorem norm_isometric_left (hx : Xᴴ*X = 1) (M : Block K k l) :
    ‖X*M‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,← l2_opNorm_conjTranspose_mul_self,← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,hx,Matrix.one_mul]

theorem norm_isometric_right (hy : Yᴴ*Y = 1) (M : Block K k l) :
    ‖M*Yᴴ‖ = ‖M‖ := by
  rw [← l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    norm_isometric_left hy,l2_opNorm_conjTranspose]

theorem frame_change (hx : Xᴴ*X = 1) (hy : Yᴴ*Y = 1) :
    ‖(X*Xᴴ)*(Y*Yᴴ)‖ = ‖Xᴴ*Y‖ := by
  rw [← Matrix.mul_assoc,norm_isometric_right hy,Matrix.mul_assoc,norm_isometric_left hx]

end BoundaryDomains.Bounds.Anchor
