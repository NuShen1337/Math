import Theoretical.Foundations.FiniteTest.LengthInput

/-! # Each vertex contributes bounded matrix tests -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s D a : ℕ} {z t : ℚ}

theorem vertex_weight (real : Bool) (h : lengthBase w n D z t ≤ s) (hd : d ≤ D) (ha : a < n) :
    (vertexTest real d a).weight w ≤ allowance s 7 := by
  obtain ⟨hb,h₁,_,h₀,_,hm,_⟩ := formula_sizes h hd
  have hu := input_weight (w := w) hb ha
  have hv := (hu.mul hu hm h₀ h₁).equalities (hu.loosen (by decide)) hm h₀ h₁
  have hw := (hu.adjoint hm).equalities (hu.loosen (by decide)) hm h₀ h₁
  have ht : (if real then imag d (input a) else Term.const 0).weight w ≤ allowance s 5 := by
    split
    · exact (hu.imaginary h₀ h₁).trans (allowance_mono (by decide))
    · exact const_weight h₀
  exact plus_weight (hw.trans (allowance_mono (by decide : 4 ≤ 6))) (plus_weight hv ht)

end BoundaryDomains.FiniteTest
