import Statement.Foundations.FiniteTestAssembly.StencilFamily

/-! # The replicated shortened rows and their private auxiliary registers -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

abbrev Links := Bundle (equations L)

abbrev widened := q.expand (Links L)

variable [Fintype I]

abbrev SectionRows := Fin (rows L).length → Row (Wires L)

abbrev sectionImage (r : SectionRows L) := batch (widened q L) r

abbrev sectionLaws := family (widened q L) (shorten L)

end BoundaryDomains.Template
