import Theoretical.Inverse.RectangularPins.LowerProjection
import Theoretical.Inverse.Rectangular.RectangularComparison

/-! # A trace criterion for rectangular partial isometries -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  [Fintype I] [Fintype J] {P : Matrix I I R} {Q : Matrix J J R}

theorem comparison_bound (F : FiniteFactor τ) (hp : Proj P) (hq : Proj Q)
    {V : Matrix J I R} (hv : Vᴴ*V=P) (h : Q*V=V) : mtrace τ P ≤ mtrace τ Q := by
  let W := V*P
  have hw : Wᴴ*W=P := by
    rw [show W = V*P from rfl,conjTranspose_mul,hp.1,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,
      hv,hp.2,hp.2]
  have he : W*P=W := by rw [show W = V*P from rfl,Matrix.mul_assoc,hp.2]
  have hr : Proj (W*Wᴴ) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_conjTranspose]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,hw,← Matrix.mul_assoc,he]
  have hqW : Q*W=W := by rw [show W = V*P from rfl,← Matrix.mul_assoc,h]
  have hqW' := congrArg Matrix.conjTranspose hqW
  rw [conjTranspose_mul,hq.1] at hqW'
  have hc := mtrace_complement F hq hr (by rw [Matrix.mul_assoc,hqW'])
  rwa [mtrace_cyclic F,hw] at hc

theorem comparison_iff (F : FiniteFactor τ) (hp : Proj P) (hq : Proj Q) :
    (∃ V : Matrix J I R, Vᴴ*V=P ∧ Q*V=V) ↔ mtrace τ P ≤ mtrace τ Q := by
  refine ⟨?_,factorComparison R τ F I J P Q hp hq⟩
  rintro ⟨V,hv,h⟩
  exact comparison_bound F hp hq hv h

end BoundaryDomains.RankRing
