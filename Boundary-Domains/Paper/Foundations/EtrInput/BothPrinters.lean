import Theoretical.Foundations.EtrInput.RewriteFormula
import Theoretical.Foundations.EtrInput.PrintIndices
import Theoretical.Foundations.EtrInput.SolveNamed
import Theoretical.Foundations.EtrInput.ConversionSizes
import Paper.Foundations.FiniteTestLoops.ClockedPrinter
import Statement.Foundations.FiniteDecision.CompilationInputs
import Theoretical.Foundations.LoopMachine.TransferPrinter

/-! # Two finite binary transducers connect the alternative encodings -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem name_machine : BinaryMachine expressionCode text rewrite :=
  Transduces.finite_alphabet (u := expressionCode) (v := text) (f := rewrite)
    (emitted rewrite_emit)

theorem index_machine : BinaryMachine write inversionCode compact :=
  Transduces.finite_alphabet (u := write) (v := inversionCode) (f := compact)
    (emitted compact_emit)

theorem binary_encoders :
    BinaryMachine expressionCode text rewrite ∧
    (∀ t, ZeroExists t ↔ root (rewrite t)) ∧
    (∀ t, (text (rewrite t)).length ≤ 2*(expressionCode t).length) ∧
    BinaryMachine write inversionCode compact ∧
    (∀ p, satisfies p ↔ yesInversion (compact p)) ∧
    ∀ p, (compact p).vars = 3*p.length+1 ∧ p.length ≤ (write p).length ∧
      (inversionCode (compact p)).length ≤ 9*p.length^2+9*p.length+3 :=
  ⟨name_machine,equation_iff,formula_length,index_machine,compaction,compact_length⟩

end BoundaryDomains.EtrInput
