import Paper.Foundations.FiniteDecision.TraceSignal
import Paper.Inverse.FiniteTrace.SourceFactor

/-! # Soundness in every tracial matrix ultraproduct -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Tracial RankRing Filter

theorem trace_ring {w : Ultrafilter ℕ} (X : V → Tracial.Product w) (f : Expr V) :
    ringValue (algebraMap ℂ _) X f = Tracial.polynomial X f := by
  induction f with
  | var i => rfl
  | const c => rfl
  | add f g hf hg => rw [ringValue,Tracial.polynomial,hf,hg]
  | mul f g hf hg => rw [ringValue,Tracial.polynomial,hf,hg]
  | adj f hf => rw [ringValue,Tracial.polynomial,hf]

theorem inv_sound {q : J → Clause V} (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    {X : Option V → Tracial.Product w} (hu : ∀ i, X i ∈ unitary (Tracial.Product w))
    (he : ∀ j, Tracial.polynomial X (presentation q j) = 0) :
    Solvable q := by
  exact recover_assignment (fixed_factor w hw) hu
    (fun j => (trace_ring X _).trans (he j))

end BoundaryDomains.FiniteTest
