import Theoretical.Inverse.Recovery.DataDirections
import Paper.Inverse.Calibration.ReadTests
import Statement.Inverse.GraphScore.LightData
import Statement.Inverse.Repair.ChargesData

/-! # Assignment recovery for the sharp graph, with one loss per occurrence -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem rank_recovery {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hp : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    ∃ U : V → Forms.Frame m, ∀ j,
      (X j).rank + badCount ((L j).value (tuple U)) (2^107*z) ≤
        m + 2^53 * missing L P j := by
  have hl : z ≤ 1/32768 := ht.trans (by norm_num)
  have hm : 10*z < 1 := by linarith
  obtain ⟨Y,hs,hy⟩ := read_tests (sharp_control hp) hm
  obtain ⟨Q,hq⟩ := choose_repairs (layout_fits (sharp_control hp)) hm
  refine ⟨Y.var,fun j => ?_⟩
  have hc := row_charge .split P hz j
  have hr := hy _ j hc (split_permitted _ hz hl _)
  have hv := hq.frame_near _ (hc.private_base (active_w L j))
  exact hr.recovered_rank hz ht hp hs (private_complement hp hq hc hv)

theorem rank_sum [Fintype J] {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hp : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    ∃ U : V → Forms.Frame m,
      totalRank X + shortCount L (tuple U) (2^107*z) ≤
        Fintype.card J * m + 2^53 * totalLoss L P := by
  obtain ⟨U,hu⟩ := rank_recovery hp hz ht
  refine ⟨U,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Finset.mul_sum] at hh
  exact hh

end BoundaryDomains.Compiler
