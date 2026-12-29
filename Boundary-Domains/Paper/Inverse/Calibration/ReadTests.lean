import Theoretical.Inverse.Calibration.MatchBase
import Paper.Inverse.Calibration.RecoverPorts
import Theoretical.Inverse.Calibration.BlockCost

/-! # The ten reference identities hold simultaneously for every error allowance -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

theorem read_tests {P : Table (Node L) (11*m)}
    (h : Fits F (setup L).control z P) (hz : 10*z < 1) :
    ∃ Y : Decoded L m, Calibrated Y ∧ ∀ (a : Allowance) (j : J),
      ChargedRow L P z a j → Permits a 25670 → Accurate P a j Y := by
  obtain ⟨Y,hy⟩ := recover_ports h hz
  obtain ⟨Z,hz,he⟩ := fix_references Y
  exact ⟨Z,hz,fun a j hc ht => he P a j (hy a j hc ht)⟩

theorem split_permitted (d : ℕ) (hz : 0 ≤ z) (ht : z ≤ 1/32768) (c : ℕ) :
    Permits (localAllowance .split d z hz c) 25670 := by
  intro _
  change ((25670 : ℕ):ℝ) * z < 1
  norm_num
  linarith

theorem mean_permitted (d : ℕ) (hz : 0 ≤ z) (c : ℕ) :
    Permits (localAllowance .meanSquare d z hz c) 25670 := by
  intro h
  contradiction

end BoundaryDomains.Compiler
