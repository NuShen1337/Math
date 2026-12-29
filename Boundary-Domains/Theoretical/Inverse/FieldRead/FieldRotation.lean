import Statement.Inverse.TestGraphs.ColumnData
import Theoretical.Inverse.Calibration.MatchBase
import Theoretical.Inverse.FieldFrames.FieldAxes

/-! # Calibrating all variables within the coefficient field -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

theorem Decoded.reference_entries (h : ∀ r, Entries F (Y.maps r).val) (i : Axis) :
    Entries F (Y.reference i).val := by
  rw [reference]
  split
  · exact h _
  · exact Entries.one F

theorem Decoded.rotation_entries (h : ∀ r, Entries F (Y.maps r).val) (r : Core L) :
    Entries F (Y.rotate Y.reference r).val := by
  have e := Decoded.reference_entries h
  exact ((e (readerPair L r).dst).star.mul (h r)).mul (e (readerPair L r).src)

theorem fixed_field (h : ∀ r, Entries F (Y.maps r).val) :
    ∃ Z : Decoded L m, Calibrated Z ∧ Program.Feasible F (tuple Z.var) ∧
      ∀ (P : Table (Node L) (11*m)) (a : Allowance) (j : J),
        Accurate P a j Y → Accurate P a j Z := by
  obtain ⟨Z,hz,hm,he⟩ := fix_with_rotation Y
  refine ⟨Z,hz,fun v => ⟨(Z.var v).property,?_⟩,he⟩
  rw [tuple,Decoded.var,hm]
  exact Decoded.rotation_entries h _

end BoundaryDomains.Compiler
