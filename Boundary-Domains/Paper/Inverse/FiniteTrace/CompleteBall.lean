import Paper.Inverse.FiniteTrace.SampleLimits
import Paper.Inverse.FiniteTrace.ClosedUnit
import Paper.Inverse.FiniteTrace.SuppressLarge

/-! # Completeness of the tracial operator unit ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem complete_ball (hw : (w : Filter ℕ) ≤ atTop) : TwoComplete (tau w) := by
  intro X hx hc
  choose A ha hb using fun i => unit_lift w (hx i)
  have he : X = fun i => quotient w (A i) := funext fun i => (ha i).symm
  rw [he] at hc hx ⊢
  obtain ⟨B,hb'⟩ := rep_complete hw A hb hc
  exact ⟨quotient w B,unit_closed hx hb',hb'⟩

end BoundaryDomains.Tracial
