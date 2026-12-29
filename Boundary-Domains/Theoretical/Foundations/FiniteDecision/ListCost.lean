import Statement.Foundations.FiniteDecision.ListCostData
import Theoretical.Inverse.Words.BundleLaws

/-! # Eliminating variable names from the compiler budget -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem product_list (f : V → ℕ) (L : List V) :
    (L.map f).prod = ∏ i : Fin L.length, f (L.get i) := by
  have h := List.map_ofFn (f := L.get) (g := f)
  rw [List.ofFn_get] at h
  rw [h,List.prod_ofFn]
  rfl

theorem cost_lengths (e : Expr V) :
    equationCost e = listCost (lengths e) := by
  simp only [equationCost,listCost,lengths,List.length_map,List.map_map,Function.comp_def,
    product_list,sum_finite_list]
  rfl

end BoundaryDomains.FiniteTest
