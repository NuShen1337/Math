import Theoretical.Bounds.MarkedFrames.FrameChange
import Theoretical.Bounds.Weights.GramLower

/-! # Trace of two projections of possibly different ranks -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable {X : Block ℝ d k} {Y : Block ℝ d l}

theorem trace_cross (X : Block ℝ d k) (Y : Block ℝ d l) :
    ((X*Xᴴ)*(Y*Yᴴ)).trace = energy (Xᴴ*Y) := by
  rw [energy,pair,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,trace_mul_comm _ Yᴴ]
  simp only [Matrix.mul_assoc]
  rfl

theorem norm_scaled (b : ℝ) (X : Block ℝ d k) :
    ‖(-2*b^2) • X‖ = 2*b^2 * ‖X‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg b),
    abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem energy_scaled (b : ℝ) (X : Block ℝ d k) :
    energy ((-2*b^2) • X) = 4*b^4 * energy X := by
  rw [energy,pair_smul,pair_comm,pair_smul,energy]
  ring

end BoundaryDomains.Bounds.Anchor
