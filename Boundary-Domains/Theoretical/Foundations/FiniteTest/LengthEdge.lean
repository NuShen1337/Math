import Theoretical.Foundations.FiniteTest.LengthInput

/-! # The expanded norm test at one edge has polynomial size -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem edge_weight {w : ℚ → ℕ} {s D a b : ℕ} {z t : ℚ} (T : Graph)
    (h : lengthBase w T.n D z t ≤ s) (hd : d ≤ D) (ha : a < T.n) (hb : b < T.n) :
    (edgesTest T d z a b).weight w ≤ allowance s 9 := by
  obtain ⟨hc,h₁,_,h₀,_,hm,hz,_⟩ := formula_sizes h hd
  unfold edgesTest
  split
  · have hg := coords_weight (w := w) hc (le_refl 2) ha.le hb.le
    exact ((input_weight hc ha).mul (input_weight hc hb) hm h₀ h₁).norm
      (hg.loosen (by decide)) hm h₀ h₁ hz
  · exact const_weight h₀

end BoundaryDomains.FiniteTest
