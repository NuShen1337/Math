import Theoretical.Inverse.Calibration.Rotations

/-! # Fixing the ten reference maps without changing the decoded table -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

theorem fix_with_rotation (Y : Decoded L m) :
    ∃ Z : Decoded L m, Calibrated Z ∧ Z.maps = Y.rotate Y.reference ∧
      ∀ (P : Table (Node L) (11*m)) (a : Allowance) (j : J),
        Accurate P a j Y → Accurate P a j Z := by
  let D := Y.reference
  let Z : Decoded L m := ⟨fun i => Y.axes i * (D i).val,Y.rotate D,Y.test,
    Y.ortho.rebase D,Y.iso⟩
  refine ⟨Z,Y.root_identity,rfl,fun P a j h => ?_⟩
  constructor
  · intro i
    change Near a 102701 (spaces (fun i => Y.axes i * (D i).val) i) _
    rw [spaces_rebase]
    exact h.axis i
  · intro r hr s
    change Near a 1200021 (onAxes (setup L) (Y.rotate D)
      (fun i => Y.axes i * (D i).val) r s) _
    rw [graph_rebase]
    exact h.port r hr s
  · exact h.trial

theorem fix_references (Y : Decoded L m) :
    ∃ Z : Decoded L m, Calibrated Z ∧
      ∀ (P : Table (Node L) (11*m)) (a : Allowance) (j : J),
        Accurate P a j Y → Accurate P a j Z := by
  obtain ⟨Z,hz,_,he⟩ := fix_with_rotation Y
  exact ⟨Z,hz,he⟩

end BoundaryDomains.Compiler
