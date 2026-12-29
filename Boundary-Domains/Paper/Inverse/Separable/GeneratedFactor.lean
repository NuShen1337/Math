import Theoretical.Inverse.Separable.Subfactor
import Theoretical.Inverse.Separable.CoreStable
import Theoretical.Inverse.Separable.AlgebraClosure
import Theoretical.Inverse.Separable.ScalarRange

/-! # A countable trace core generates a separable subfactor containing the given set -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R] [StarModule ℂ R]

theorem generated_factor (F : FiniteFactor τ)
    (hp : ∃ A : Set R, A.Countable ∧ ∀ B, A ⊆ B → TraceDense τ B)
    (hs : S.Countable) :
    ∃ B : StarSubalgebra ℂ R, S ⊆ (B : Set R) ∧
      FiniteFactor (fun Z : B => τ Z.val) ∧ TwoSeparable (fun Z : B => τ Z.val) := by
  obtain ⟨A,ha,ht⟩ := hp
  obtain ⟨C,hc,hz⟩ := scalar_seed F
  obtain ⟨D,hd,H⟩ := trace_core τ ((ha.union hc).union hs)
  obtain ⟨B,hb⟩ := closed_algebra F H (hz D (fun _ h => hd (Or.inl (Or.inr h))))
  refine ⟨B,fun X h => (hb X).mpr (nearby_self F (hd (Or.inr h))),?_⟩
  exact factor_subset F H hb (ht D (fun _ h => hd (Or.inl (Or.inl h))))

end BoundaryDomains.Tracial
