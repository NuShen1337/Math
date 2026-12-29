import Statement.Inverse.FieldRead.FieldBundle
import Theoretical.Inverse.FieldRead.StrictPolar

/-! # Extracting all reader unitaries on the same axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {R K : Type} {D : Layout R K} {P : Table (Site R K) d}

theorem FieldBundle.middle_field (B : FieldBundle F D P m) (r : R) :
    Entries F (middle (B.frames.panel D r)) := by
  apply middle_entries
  intro i
  rw [Choices.panel,dite_eq_right (by decide : Prompt.c₂ ≠ .r₁)]
  exact B.extraField _ _ i

theorem FieldBundle.reader (B : FieldBundle F D P m) (r : R) :
    ∃ U : Forms.Frame m, Entries F U.val ∧ ∀ a : Allowance, a.method = .split → a.z = 0 →
      Related a (B.frames.panel D r) →
      (∀ i, Near a 102680 (spaces (B.axes (D.host r)) i) (B.frames.base (D.host r) i)) →
      ∀ s, Near a 1200000 (selected (B.frames.panel D r) s)
        (axisGraph (B.axes (D.host r)) (D.pair r).src (D.pair r).dst U.val s) := by
  obtain ⟨U,hf,he⟩ := read_field_ports (B.frames.panel D r) (B.axes (D.host r))
    (D.pair r).src (D.pair r).dst (B.orthogonal _) (B.axisField _) (B.middle_field r)
  exact ⟨U,hf,fun a ha hz hr h => he a ha hz hr (h _) (h _)⟩

end BoundaryDomains.Compiler
