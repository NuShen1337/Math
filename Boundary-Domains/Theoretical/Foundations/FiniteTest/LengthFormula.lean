import Theoretical.Foundations.FiniteTest.LengthVertex
import Theoretical.Foundations.FiniteTest.LengthEdge
import Theoretical.Foundations.FiniteTest.LengthScore

/-! # A common bound for the fixed-order and capped polynomials -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem formula_weight {w : ℚ → ℕ} {s D : ℕ} {z t : ℚ} (real : Bool) (T : Graph)
    (h : lengthBase w T.n D z t ≤ s) (hd : d ≤ D) :
    (formula real T d z t).weight w ≤ allowance s 13 := by
  obtain ⟨_,_,hn,h₀,_⟩ := formula_sizes h hd
  have hu : (Term.total T.n (vertexTest real d)).weight w ≤ allowance s 8 :=
    term_total_weight h₀ hn fun _ ha => vertex_weight real h hd ha
  have hv : (Term.total T.n fun a => Term.total T.n (edgesTest T d z a)).weight w ≤ allowance s 11 :=
    term_total_weight h₀ hn fun _ ha => term_total_weight h₀ hn fun _ hb => edge_weight T h hd ha hb
  exact plus_weight ((total_weight h hd).trans (allowance_mono (by decide : 3 ≤ 12)))
    (plus_weight (hu.trans (allowance_mono (by decide : 8 ≤ 11))) hv)

theorem cap_weight (w : ℚ → ℕ) (T : Graph) (real : Bool) (D : ℕ) (z t : ℚ) :
    (capsFormula real T D z t).weight w ≤ allowance (lengthBase w T.n D z t) 14 := by
  obtain ⟨_,hs,_,_,ho,_⟩ := formula_sizes (le_refl (lengthBase w T.n D z t)) (le_refl D)
  exact (prod_weight ho fun _ hi => formula_weight real T le_rfl hi).trans (bounded_total hs)

end BoundaryDomains.FiniteTest
