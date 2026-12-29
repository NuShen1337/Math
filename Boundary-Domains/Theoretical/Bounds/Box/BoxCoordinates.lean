import Theoretical.Bounds.Box.OrthogonalBlocks
import Theoretical.Foundations.Reader.AxisColumns

/-! # Testing the equality of two row coordinates with a signed port -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem zero_row (ha : Aᴴ * A = 1) (T : Block ℂ d n) :
    plane A * T = 0 ↔ Aᴴ*T=0 := by
  constructor
  · intro h
    have he := congrArg (fun M : Block ℂ d n => Aᴴ*M) h
    simp only [plane,← Matrix.mul_assoc,ha,Matrix.one_mul,Matrix.mul_zero] at he
    exact he
  · intro h
    rw [plane,Matrix.mul_assoc,h,Matrix.mul_zero]

theorem port_eq {M : Square s} (hb : Bᴴ*B=1)
    (h : AxisMap (plane A) (plane B) (transport A B M)) (ho : plane A * plane B = 0)
    (σ : Bool) (T : Block ℂ d n) :
    graph (plane A) (plane B) (transport A B M) (!σ) * T = 0 ↔
      Bᴴ * T = Reader.flip σ M * (Aᴴ * T) := by
  rw [h.graph_zero ho]
  have he : -(Reader.flip (!σ) (transport A B M) * T) =
      B * (Reader.flip σ M * (Aᴴ*T)) := by
    cases σ <;> simp [Reader.flip,transport,Matrix.mul_assoc]
  rw [he,plane,Matrix.mul_assoc]
  constructor
  · intro e
    have he' := congrArg (fun X : Block ℂ d n => Bᴴ * X) e
    simpa only [← Matrix.mul_assoc,hb,Matrix.one_mul] using he'
  · intro e;rw [e]

end BoundaryDomains.Bounds.Panels
