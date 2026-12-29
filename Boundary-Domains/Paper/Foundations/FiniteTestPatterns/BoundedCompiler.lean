import Theoretical.Foundations.FiniteTestPatterns.SameWire
import Theoretical.Foundations.FiniteTestPatterns.KnownRule
import Theoretical.Foundations.FiniteTestPatterns.WordInj
import Paper.Foundations.FiniteTestPatterns.PatternPrinter

/-! # An explicit polynomial algorithm for arbitrary lists of bounded equation types -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

open Filter

set_option synthInstance.maxSize 2048

theorem bounded_compiler (L : I → Expr W) :
    Function.Injective (BoundedList.tape (I := I) (W := W)) ∧
    ∃ g : BoundedList I W → Graph, Transduces BoundedList.tape (fun p => graphCode (g p)) ∧
      ∀ p, ∃ q : ℕ, (g p).n = 11*q ∧
        (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F (g p).G.Adj d z ≤ q) ∧
        (∀ m, 0 < m → HasModel .complex (p.apply L) m →
          optimum .complex (g p).G.Adj (11*m) 0 = q) ∧
        (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → q ≤ optimum F (g p).G.Adj d 0 →
          ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (p.apply L) m) ∧
        (q ≤ soft .complex (g p).G.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
          ∃ X : Fin p.vars → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
            ∀ j, Tracial.polynomial X (p.apply L j) = 0) := by
  exact ⟨list_injective,pattern_printer (listInput I W) list_legible L
    BoundedList.kind list_chooser⟩

end BoundaryDomains.Bounded
