import Paper.Foundations.FiniteTestCompiler.TimedReductions
import Theoretical.Foundations.LoopMachine.TransferPrinter
import Paper.Foundations.FiniteDecision.ReductionBounds
import Theoretical.Foundations.FiniteDecision.ClauseCode
import Theoretical.Foundations.FiniteDecision.ReductionClosure

/-! # Polynomial-time completeness at the two physical orders -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Bounded Template

theorem formula_machine (real : Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime graphCode expressionCode (fixedFormula real)) :=
  Transduces.tm2 (u := graphCode) (v := expressionCode) (f := fixedFormula real)
    (formula_algorithm real)

theorem formula_binary (real : Bool) :
    BinaryMachine graphCode expressionCode (fixedFormula real) :=
  Transduces.finite_alphabet (u := graphCode) (v := expressionCode) (f := fixedFormula real)
    (formula_algorithm real)

theorem ratio_member (real : Bool) : InExistsReal (ratioProblem real) := by
  exact Reduces.one (A := ratioProblem real) (B := feasibility)
    graph_injective expression_injective (fixedFormula real) (formula_machine real)
    (fun T => ((fixed_real_query real).2 T).1)

theorem compiled_reduction :
    ∃ g : Inversion → Graph, BinaryMachine inversionCode graphCode g ∧
      (∀ p, ReplicaOutput p (g p) ∧ hardScores p (g p)) ∧
      ∀ real, Reduces inversion (ratioProblem real) := by
  obtain ⟨g,hg,hp⟩ := replica_printer
  have hm := Transduces.tm2 (u := inversionCode) (v := graphCode) (f := g) hg
  have hb := Transduces.finite_alphabet (u := inversionCode) (v := graphCode) (f := g) hg
  have hs := fun p => replica_scores (hp p)
  refine ⟨g,hb,fun p => ⟨hp p,hs p⟩,fun real => ?_⟩
  exact Reduces.one (A := inversion) (B := ratioProblem real)
    inversion_injective graph_injective g hm (fun p => (ratio_iff (hs p) real).symm)

theorem fixed_etr_complete (source : InversionHardness) :
    CompleteExistsReal (ratioProblem false) ∧ CompleteExistsReal (ratioProblem true) ∧
    (∀ real, BinaryMachine graphCode expressionCode (fixedFormula real)) ∧
    ∃ g : Inversion → Graph, BinaryMachine inversionCode graphCode g ∧
      ∀ p, ReplicaOutput p (g p) ∧
        (∀ d, 0 < d →
          ((g p).n / (11:ℝ) ≤ optimum .complex (g p).G.Adj d 0 ↔
            Solvable p.clause ∧ 11 ∣ d) ∧
          ((g p).n / (11:ℝ) ≤ optimum .real (g p).G.Adj d 0 ↔
            Solvable p.clause ∧ 22 ∣ d)) ∧
        (¬Solvable p.clause → soft .complex (g p).G.Adj < (g p).n / (11:ℝ)) := by
  obtain ⟨g,hg,hp,hr⟩ := compiled_reduction
  have hc := fun real => complete_from_inversion source (ratio_member real) (hr real)
  exact ⟨hc false,hc true,formula_binary,g,hg,hp⟩

end BoundaryDomains.FiniteTest
