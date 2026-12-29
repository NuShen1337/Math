import Paper.Inverse.FieldList.CompiledProgram
import Paper.Inverse.Cubic.CubicConversion
import Paper.Inverse.Assembly.Transfer

/-! # All three readings after the cubic conversion -/

noncomputable section
namespace BoundaryDomains.Controller

open Program
open scoped Classical

variable {V J : Type}

theorem cubic_prices [Fintype J] (siegel : Factor.SiegelFourSquares) (f : J → Expr V) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (U : SimpleGraph Y) (m : ℕ),
      U.Connected ∧ U.IsRegularOfDegree 3 ∧ r ≤ U.girth ∧
      Readings U (m-best .rational f 0) (m-best .complex f 0) (m-limiting .complex f) := by
  obtain ⟨p,G,K,ρ,hK,hρ,hc,ha,hb⟩ := Compiler.compiled_program siegel f
  have hh := (order_accounting (zero_lt_one.trans_le hK) hρ hc ha hb).1
  obtain ⟨Y,fY,U,j,B,s,h₁,h₂,h₃,ht,_⟩ := Cubic.cubic_conversion G (le_max_left 3 r)
  have he := ht.readings hh
  refine ⟨Y,fY,U,Compiler.quota p (2^240)+j,h₁,h₂,(le_max_right _ _).trans h₃,?_⟩
  rw [Nat.cast_add]
  exact ⟨he.arithmetic.trans (by ring),he.analytic.trans (by ring),he.limiting.trans (by ring)⟩

end BoundaryDomains.Controller
