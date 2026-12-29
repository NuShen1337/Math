import Theoretical.Foundations.FiniteTest.LengthInput

/-! # Size of the trace and slack equation -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem total_weight {w : ℚ → ℕ} {s D : ℕ} {z t : ℚ}
    (h : lengthBase w n D z t ≤ s) (hd : d ≤ D) :
    (totalTest n d t).weight w ≤ allowance s 3 := by
  obtain ⟨hc,h₁,h₂,h₀,_,hm,_,ht⟩ := formula_sizes h hd
  have hs : slack.weight w ≤ allowance s 0 := by
    simp only [slack,Term.weight,allowance_zero]
    omega
  have hl : (traces n d).weight w ≤ allowance s 2 :=
    term_total_weight h₀ h₂ fun _ ha => term_total_weight h₀ h₁ fun i hi =>
      (input_weight (w := w) hc ha i hi i hi).1
  have hc' : (Term.total d (fun _ => .const t)).weight w ≤ allowance s 1 :=
    term_total_weight h₀ h₁ fun _ _ => const_weight ht
  have hh := gap_weight hm hl (plus_weight hc' (square_weight hs))
  have hmin := allowance_min s 2
  have hlarge : 64 * allowance s 2 ≤ allowance s 3 := allowance_large s 2
  exact hh.trans (by omega)

end BoundaryDomains.FiniteTest
