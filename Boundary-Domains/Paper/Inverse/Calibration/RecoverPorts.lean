import Paper.Inverse.Balance.CorrectAxes
import Theoretical.Inverse.Calibration.IdealPorts
import Statement.Inverse.Calibration.DecodedData
import Theoretical.Inverse.Cells.MarkCharges
import Theoretical.Inverse.CostGraph.Restriction

/-! # One matrix per variable reader, before any individual equation is charged -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem recover_ports {P : Table (Node L) (11*m)}
    (h : Fits F (setup L).control z P) (hz : 10*z < 1) :
    ∃ Y : Decoded L m, ∀ (a : Allowance) (j : J),
      ChargedRow L P z a j → Permits a 25670 → Accurate P a j Y := by
  have h₀ := layout_fits h
  obtain ⟨Q,hq⟩ := choose_repairs h₀ hz
  obtain ⟨Z,ho,he⟩ := hq.equalize h₀
  let D := (setup L).layout
  choose U hu using fun r : Core L =>
    read_ports (Q.panel D (.inl r)) (Z none)
      (readerPair L r).src (readerPair L r).dst (ho none)
  let Y : Decoded L m := ⟨Z none,U,fun u => Z (some u) 0,ho none,
    fun u => (ho (some u)).iso 0⟩
  refine ⟨Y,fun a j hc ht => ?_⟩
  have hm := he a none hc.main_star ht
  constructor
  · exact fun i => (hm i).2
  · intro r hr s
    have hv := hc.reader hr
    have ht' := hu r a (hq.related h₀ hv) (hm _).1 (hm _).1 s
    have hf := hq.panel_near hv .c₂ (.inl (false,s))
    exact ht'.rev.trans hf
  · intro u ha
    exact (he a (some u) (hc.private_star ha) ht 0).2

end BoundaryDomains.Compiler
