import Statement.Foundations.FiniteTestTemplates.RenameRows
import Theoretical.Inverse.Averages.GateEval
import Theoretical.Inverse.Division.DivisionEval

/-! # Renaming commutes with matrix evaluation on every tested row -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem row_value (r : Row V) (f : V → W) (X : Table W d) :
    (renamed r f).value X = r.value (X ∘ f) := by
  simp only [Row.value,renamed,signedProduct,List.map_map,Function.comp_def,
    rename_atom (X := X ∘ f) (Y := X) f (fun _ => rfl)]
  rfl

theorem column_value (q : J → Clause V) {L : I → Expr (Port ⊕ U)}
    {r : I → Row (Port ⊕ U)} (h : ∀ i, ∀ {d : ℕ} (X : Table _ d),
      (r i).value X = eval X (L i))
    (j : Index V J × I) (X : Table (Registers V J U) d) :
    (columns q r j).value X = eval X (stacked q L j) := by
  rw [columns,row_value,h,stacked,eval_rename]

end BoundaryDomains.Template
