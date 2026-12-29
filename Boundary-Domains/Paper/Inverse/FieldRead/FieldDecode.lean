import Paper.Inverse.FieldRead.FieldInput
import Theoretical.Inverse.FieldRead.StrictPorts
import Paper.Inverse.Calibration.ReadTests
import Theoretical.Inverse.FieldRead.FieldRotation

/-! # Joint recovery at zero tolerance with a single choice per variable -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {P : Table (Node L) (11*m)}

theorem field_decode (h : Fits F (setup L).control 0 P)
    (B : FieldBundle F (setup L).layout P m) :
    ∃ Y : Decoded L m, Calibrated Y ∧ Program.Feasible F (tuple Y.var) ∧
      ∀ j, Accurate P (localAllowance .split (11*m) 0 le_rfl (missing L P j)) j Y := by
  have h₀ := layout_fits h
  have hq := B.repaired
  choose U hf hu using fun r : Core L => B.reader (.inl r)
  let Y : Decoded L m := ⟨B.axes none,U,fun u => B.axes (some u) 0,B.orthogonal none,
    fun u => (B.orthogonal (some u)).iso 0⟩
  obtain ⟨Z,hz,hF,he⟩ := fixed_field (Y := Y) hf
  refine ⟨Z,hz,hF,fun j => he P _ j ?_⟩
  let a := localAllowance .split (11*m) 0 le_rfl (missing L P j)
  have ht : Permits a 25670 := split_permitted _ le_rfl (by norm_num) _
  have hc := row_charge .split P (show 0 ≤ (0:ℝ) from le_rfl) j
  have hm (i) := B.balanced none a i (hq.star_rank h₀ hc.main_star ht i)
  constructor
  · obtain ⟨r,hr,_,hu⟩ := hc.main_star 0
    have hv := hu.base
    rw [hr] at hv
    exact fun i => (hm i).trans (hq.frame_near _ hv i)
  · intro r hr s
    have hv := hc.reader hr
    have hh := hu r a rfl rfl (hq.related h₀ hv) hm s
    exact hh.rev.trans (hq.panel_near hv .c₂ (.inl (false,s)))
  · intro u ha
    have hv := B.balanced (some u) a 0 (hq.star_rank h₀ (hc.private_star ha) ht 0)
    exact hv.trans (hq.frame_near _ (hc.private_base ha) 0)

end BoundaryDomains.Compiler
