import Theoretical.Inverse.Readout.TransportStep
import Theoretical.Inverse.Readout.RunError

/-! # The trajectory recovers every signed word from a common assignment -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

open Forms

variable {P : Table (Node L) (11*m)}

theorem Accurate.word_blocks (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (i : Axis) :
    Near a (2^42) (Y.block (Wsite L j) i)
      (script L Y.var (Wsite L j) i * Y.block (Wsite L j) 0) := by
  by_cases hi : i ∈ (L j).path
  · exact (L j).run_error (tuple_feasible Y.var) (h.step hp hc hs) i hi
  · rw [supports_zero L Y.var _ _ hi,Matrix.zero_mul]
    exact (h.excluded hp hc (active_w L j) hi).weak (by decide)

theorem Accurate.word_distance (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y) :
    Near a (2^51) (plane ((L j).trailCol Y.axes (tuple Y.var))) (P (Wnode L j)) := by
  have ht := Y.trial_plane (Wsite L j) (Y.bounded _ 0) (h.word_blocks hp hc hs)
  exact (ht.rev.trans (h.trial _ (active_w L j))).weak (by decide)

end BoundaryDomains.Compiler
