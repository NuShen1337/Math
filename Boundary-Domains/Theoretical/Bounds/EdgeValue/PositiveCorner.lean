import Theoretical.Bounds.Placement.FieldMask
import Theoretical.Foundations.Costs.SupportCut
import Statement.Bounds.EndpointTest.EdgeCosts

/-! # Positivity uses only the two endpoint projections and the scale -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem corner_positive (t k : ℕ) (hu : IsProjection P) (hv : IsProjection Q) :
    (compress t k P Q).PosSemidef := by
  have hm := hv.positive.mul_mul_conjTranspose_same P
  rw [hu.hermitian] at hm
  have hx : 0 ≤ (delta t k)⁻¹ := by unfold delta; positivity
  rw [compress,← Complex.ofReal_inv]
  exact hm.smul (show (0:ℂ) ≤ ((delta t k)⁻¹:ℝ) from Complex.nonneg_iff.mpr ⟨hx,rfl⟩)

theorem measured_positive [Fintype V] (hm : Measured F G b k n t p P) :
    P.PosSemidef := by
  obtain ⟨_,_,T,ht,_,_,he⟩ := hm
  rw [he]
  exact corner_positive t k (ht.fits.proj _) (ht.fits.proj _)

end BoundaryDomains.Bounds.Capacity
