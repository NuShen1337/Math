import Paper.Foundations.FiniteTestPatterns.BoundedCompiler
import Statement.Foundations.FiniteDecision.CompilationInputs
import Theoretical.Foundations.LoopMachine.TransferPrinter

/-! # A binary stack machine for the bounded-equation compiler -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

open Filter

set_option synthInstance.maxSize 2048

theorem bounded_machine (L : I → Expr W) :
    Function.Injective (BoundedList.tape (I := I) (W := W)) ∧
    ∃ g : BoundedList I W → Graph, BinaryMachine BoundedList.tape graphCode g ∧
      ∀ p, ∃ q : ℕ, (g p).n = 11*q ∧
        (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F (g p).G.Adj d z ≤ q) ∧
        (∀ m, 0 < m → HasModel .complex (p.apply L) m →
          optimum .complex (g p).G.Adj (11*m) 0 = q) ∧
        (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → q ≤ optimum F (g p).G.Adj d 0 →
          ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (p.apply L) m) ∧
        (q ≤ soft .complex (g p).G.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
          ∃ X : Fin p.vars → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
            ∀ j, Tracial.polynomial X (p.apply L j) = 0) := by
  obtain ⟨hi,g,hg,he⟩ := bounded_compiler L
  exact ⟨hi,g,Transduces.finite_alphabet (u := BoundedList.tape) (v := graphCode)
    (f := g) hg,he⟩

end BoundaryDomains.Bounded
