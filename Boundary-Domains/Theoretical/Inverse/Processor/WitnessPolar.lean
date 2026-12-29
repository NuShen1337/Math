import Statement.Inverse.Processor.Registers
import Theoretical.Inverse.Dimension.PolarComplete

/-! # Unitary repair in the full algebra -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

theorem repairs_top (D : Scale R) : Repairs D ⊤ := by
  intro X _
  have hx : D.Close (D.rk (star X*X-1)) (star X*X) 1 := le_rfl
  obtain ⟨U,h,h'⟩ := D.polar (.one _) (.one _) rfl (mul_one X) (one_mul X) hx
  exact ⟨U,Subring.mem_top _,Unitary.mem_iff.mpr ⟨h.left,h.right⟩,h'⟩

end BoundaryDomains.Controller
