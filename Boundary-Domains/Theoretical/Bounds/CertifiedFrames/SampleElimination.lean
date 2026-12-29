import Theoretical.Bounds.CertifiedFrames.PositiveSearch
import Theoretical.Bounds.CertifiedFrames.SampleProduct
import Theoretical.Bounds.CertifiedFrames.SampleRoot

/-! # Streaming the residual and its normalized pivot column -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem sample_elimination (ha : Records A P) (hj : 0 < lower (A i i) j) :
    Records (eliminate A i j) (residual P i) := by
  intro u v
  let x := (P u v).re - ((P i i).re)⁻¹ * ((P u i).re * (P v i).re)
  have hx : residual P i u v = (x:ℂ) := by
    dsimp only [residual,x,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,Pi.star_apply,Matrix.col_apply]
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_mul,
      real_entry (ha u v).1,real_entry (ha i i).1,real_entry (ha u i).1]
    have hv : star (P v i) = ((P v i).re:ℂ) := by
      conv_lhs => rw [← real_entry (ha v i).1]
      simp
    rw [hv]
  rw [hx]
  exact ⟨rfl,sample_difference (ha u v).2
    (sample_product (sample_reciprocal (ha i i).2 hj)
      (sample_product (ha u i).2 (ha v i).2))⟩

theorem sample_column (ha : Records A P) (hj : 0 < lower (A i i) j) (u : Fin d) :
    (normalized P i u).im = 0 ∧
      Approximates (factorColumn A i j u) (normalized P i u).re := by
  have hi := (Complex.pos_iff.mp (pivot_positive ha hj)).1
  have he : normalized P i u = ((Real.sqrt (((P i i).re)⁻¹) * (P u i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,real_entry (ha u i).1]
    rfl
  rw [he]
  exact ⟨rfl,sample_product
    (sample_root (sample_reciprocal (ha i i).2 hj) (inv_nonneg.mpr hi.le)) (ha u i).2⟩

end BoundaryDomains.Bounds.FrameCode
