import Statement.Bounds.Panel.PanelDisplay
import Theoretical.Foundations.Reader.CliqueRank

/-! # The spare axis fixes the dimension of the entire frame -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem order_size [Fintype I] {D : Diagram I R K} {P : Table (Option I) d}
    {T : Table K d} {U : Table R d} (h : Display D F s P T U) :
    d = (Fintype.card I + 1)*s := by
  have he := h.axes.full_iff.mpr h.full
  simpa only [totalRank,h.size,sum_const,card_univ,Fintype.card_option,smul_eq_mul] using he.symm

end BoundaryDomains.Bounds.Panels
