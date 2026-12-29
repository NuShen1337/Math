import Theoretical.Foundations.FiniteDecision.DummyAxis
import Theoretical.Foundations.FiniteDecision.SignalEval

/-! # Real solutions require even order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem real_star {U : Square d} (h : ∀ i j, Coeff.real.admits (U i j)) :
    star U = Uᵀ := by
  ext i j
  apply Complex.ext
  · simp
  · have ht : (U j i).im = 0 := h j i
    simp [ht]

theorem even_model {q : J → Clause V} (h : HasModel .real (presentation q) d) : 2 ∣ d := by
  obtain ⟨X,hx,he⟩ := h
  simp_rw [← ring_eval] at he
  have hk := skew_square (hx none).1 ((read_all q X).mp he).2.1
  apply skew_even _ (skew_det hk)
  rw [real_star (hx none).2,transpose_sub,transpose_transpose,neg_sub]

end BoundaryDomains.FiniteTest
