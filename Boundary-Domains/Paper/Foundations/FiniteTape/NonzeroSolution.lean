import Paper.Foundations.FiniteTestPatterns.BoundedMachine
import Paper.Inverse.TraceAlgebra.TraceClass

/-! # A limiting perfect score produces a solution in a nonzero unital tracial quotient -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective Filter
open FiniteTest hiding Test
open scoped Classical

theorem nonzero_tracial (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    (1 : Tracial.Product w) ≠ 0 ∧ Tracial.tau w 1 = 1 := by
  have hi := Tracial.scalar_limit hw 1
  have hz := Tracial.scalar_limit hw 0
  rw [map_one] at hi
  rw [map_zero] at hz
  exact ⟨fun h => one_ne_zero (hi.symm.trans ((congrArg (Tracial.tau w) h).trans hz)),hi⟩

theorem compiled_quotient {I W : Type} [Fintype I] [Fintype W] (L : I → Expr W) :
    Function.Injective (BoundedList.tape (I := I) (W := W)) ∧
    ∃ g : BoundedList I W → Graph, BinaryMachine BoundedList.tape graphCode g ∧
      ∀ p, ∃ q : ℕ, (g p).n = 11*q ∧
        (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F (g p).G.Adj d z ≤ q) ∧
        (∀ m, 0 < m → HasModel .complex (p.apply L) m →
          optimum .complex (g p).G.Adj (11*m) 0 = q) ∧
        (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → q ≤ optimum F (g p).G.Adj d 0 →
          ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (p.apply L) m) ∧
        (q ≤ soft .complex (g p).G.Adj → ∃ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop ∧
          (1 : Tracial.Product w) ≠ 0 ∧ Tracial.tau w 1 = 1 ∧
          ∃ X : Fin p.vars → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
            ∀ j, Tracial.polynomial X (p.apply L j) = 0) := by
  obtain ⟨hi,g,hg,he⟩ := bounded_machine L
  refine ⟨hi,g,hg,fun p => ?_⟩
  obtain ⟨q,hq,hc,hl,hr,hm⟩ := he p
  refine ⟨q,hq,hc,hl,hr,fun h => ?_⟩
  let w := Ultrafilter.of (atTop : Filter ℕ)
  have hw : (w : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact ⟨w,hw,(nonzero_tracial w hw).1,(nonzero_tracial w hw).2,hm h w hw⟩

end BoundaryDomains.Bounded
