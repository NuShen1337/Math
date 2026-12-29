import Theoretical.Foundations.FiniteDecision.PrefixCode
import Statement.Foundations.FiniteDecision.TermCode

/-! # Unambiguous variable identifiers -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem key_prefix {x y : Key} {s t : List Bool} :
    keyCode x ++ s = keyCode y ++ t ↔ x = y ∧ s = t := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  obtain ⟨i,j,k,l,m,n⟩ := y
  simp only [keyCode,List.append_assoc,unit_prefix,Prod.mk.injEq,and_assoc]

end BoundaryDomains.FiniteTest
