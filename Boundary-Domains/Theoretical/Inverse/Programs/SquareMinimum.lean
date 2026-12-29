import Theoretical.Inverse.Programs.ProgramEval

/-! # An actual minimizer of the sum of the normalized squared errors -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

theorem square_continuous (L : J → Expr V) (m : ℕ) :
    Continuous (fun X : Table V m => ∑ j, hsSquare (eval X (L j))) := by
  apply continuous_finsetSum
  intro j _
  have he := eval_continuous m (L j)
  exact (Complex.continuous_re.comp (he.star.mul he).matrix_trace).div_const _

theorem complex_compact [Fintype V] :
    IsCompact {X : Table V m | Feasible .complex X} := by
  rw [isCompact_iff_isSeqCompact]
  intro A ha
  exact compact_tuple (F := .complex) (A := A) ha

theorem square_minimum [Fintype V] (L : J → Expr V) (m : ℕ) :
    ∃ Y : Table V m, Feasible .complex Y ∧
      ∀ X : Table V m, Feasible .complex X →
        ∑ j, hsSquare (eval Y (L j)) ≤ ∑ j, hsSquare (eval X (L j)) := by
  have hn : {X : Table V m | Feasible .complex X}.Nonempty := ⟨_,feasible_identity _ _⟩
  obtain ⟨Y,hy,he⟩ := complex_compact.exists_isMinOn hn (square_continuous L m).continuousOn
  exact ⟨Y,hy,fun X hx => he hx⟩

end BoundaryDomains.Program
