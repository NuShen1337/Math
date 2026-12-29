import Statement.Inverse.GraphScore.LightData
import Statement.Inverse.GraphScore.SharpData
import Theoretical.Inverse.GraphScore.SimpleReader

/-! # The graph constructions have no self-loops -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem Tests.no_loop {R K : Type} (S : Tests R K) (x : Control R K) : ¬S.control x x := by
  rintro (he|⟨u,rfl,⟨i,_,h⟩|⟨w,_,h⟩⟩)
  · exact S.layout.no_loop _ he
  · simp [testSite,mainAxis,rail] at h
  · contradiction

variable (L : J → Row V)

theorem finish_no_loop (x : Node L) : ¬finish L x x := by
  rintro (he|⟨j,rfl,h⟩)
  · exact (setup L).no_loop x he
  · simp [Tnode,Wnode,testSite,rail,Tsite,Wsite] at h

theorem light_no_loop (x : Light L) : ¬lightGraph L x x := by
  exact finish_no_loop L _

theorem sharp_no_loop (B : ℕ) (x : Sharp L B) : ¬sharpGraph L B x x := by
  change ¬sharpEdge L (sharpName L B x) (sharpName L B x)
  cases sharpName L B x with
  | inl a => exact (setup L).no_loop a
  | inr _ => exact id

end BoundaryDomains.Compiler
