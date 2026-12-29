import Theoretical.Bounds.LengthForms.PositiveRational
import Theoretical.Bounds.LengthForms.MixNorm

/-! # Rescaling a single line over the real or complex field -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem real_length (hf : F = .real ∨ F = .complex)
    (hp : IsProjection P) (he : Entries F P) (hr : 0 < P.rank) (hx : 0 < x) :
    ∃ U, Column F P U x := by
  obtain ⟨y,hy,_,U,hu⟩ := sample_line hp he hr
  let a := Real.sqrt (x.re/y.re)
  have ha : F.admits (a:ℂ) := by
    rcases hf with rfl|rfl
    · exact Complex.ofReal_im _
    · trivial
  have hg : star (a:ℂ)*(a:ℂ)*y = x := by
    have hy' := (Complex.pos_iff.mp hy).1
    have hb : a*a*y.re = x.re := by
      rw [← sq,Real.sq_sqrt (div_nonneg (Complex.pos_iff.mp hx).1.le hy'.le),
        div_mul_cancel₀ _ hy'.ne']
    calc
      _ = (↑(a*a*y.re):ℂ) := by push_cast; rw [of_re hy]; simp
      _ = x := by rw [hb,of_re hx]
  have hv := scale_line hu ha
  rw [hg] at hv
  exact ⟨_,hv⟩

end BoundaryDomains.Bounds.Bag
