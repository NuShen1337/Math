import Statement.Inverse.FieldRead.FieldBundle
import Theoretical.Inverse.FieldBalance.FieldBalance
import Theoretical.Inverse.FieldBalance.LiftRepair

/-! # Completing and balancing one frame on the original space -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge Factor

theorem frame_bundle {T : Table Axis (11*m)} (h : Fits F (fun i j => i ≠ j) 0 T) :
    ∃ (Q : Table Axis (11*m*copies F)) (Z : Axes (11*m*copies F) (m*copies F)),
      Repaired 0 (fun i => amplify (copies F) (T i)) Q ∧ Orthogonal Z ∧
      (∀ i, Entries F (Z i)) ∧ ∀ (a : Allowance) (i : Axis),
        |((Q i).rank:ℝ) - (m*copies F:ℕ)| ≤ 2*a.charge 25670 →
          Near a 102680 (spaces Z i) (Q i) := by
  obtain ⟨S,hs,hf,hu,he⟩ := close_field_clique h 0
  obtain ⟨Z,hz,hZ,hb⟩ := balanced_field hs hf
  exact ⟨_,Z,lifted_completion h hs hu he _,hz,hZ,hb⟩

end BoundaryDomains.Compiler
