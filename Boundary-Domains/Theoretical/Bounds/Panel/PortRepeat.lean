import Theoretical.Bounds.Panel.PanelAmplify
import Theoretical.Inverse.FieldList.FieldAverage

/-! # Amplifying a partial isometry and its two graph projections -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem axis_repeat (k : ℕ) (h : AxisMap P Q U) :
    AxisMap (amplify k P) (amplify k Q) (amplify k U) := by
  constructor
  · rw [← amplify_star,← amplify_mul,h.source]
  · rw [← amplify_star,← amplify_mul,h.target]
  · rw [← amplify_mul,h.right]
  · rw [← amplify_mul,h.left]

theorem graph_repeat (k : ℕ) (P Q U : Square d) (σ : Bool) :
    graph (amplify k P) (amplify k Q) (amplify k U) σ = amplify k (graph P Q U σ) := by
  cases σ <;> simp only [graph,Reader.flip,Bool.false_eq_true,ite_false,ite_true,Short.repeat_scalar_mul,
    map_add,map_neg,amplify_star]

theorem next_axis (h : AxisMap P Q U) (ha : Aᴴ*A=1) (he : plane A=P) :
    (U*A)ᴴ*(U*A)=1 ∧ plane (U*A)=Q := by
  have hx : P*A=A := he ▸ plane_fixed ha
  constructor
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,h.source,
      Matrix.mul_assoc,hx,ha]
  · rw [plane,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U _ Aᴴ,
      show A*Aᴴ=P from he,h.right,h.target]

end BoundaryDomains.Bounds.Panels
