import Theoretical.Inverse.CostGraph.Substitution
import Theoretical.Inverse.Cells.MarkCharges
import Paper.Inverse.Repair.AxisRanks
import Theoretical.Inverse.CostGraph.LossSums

/-! # The excess at a data vertex is paid for by its own row -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {X : Table J d}

theorem substitute_loss (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 10*z < 1) (j : J) :
    (X j).rank ≤ (P (Wnode L j)).rank + missing L P j := by
  have hu := clique_cap (substitute_fits h j) hz
  have hr := replace_total L P X j
  have he := missing_contains P j (wbase (L j))
  rw [markLost,wbase,markAt,Layout.base_score] at he
  change d - totalRank (P ∘ rail (some (Wsite L j))) ≤ missing L P j at he
  omega

theorem trial_rank {P : Table (Node L) (11*m)} {Q : AllFrames L (11*m)}
    (h : Repairs (setup L).layout P z Q) (hp : Fits F (setup L).control z P)
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) {u : Trial L} (ha : activeTest L j u) :
    (P (testSite u)).rank ≤ m + 51361*missing L P j := by
  let a := localAllowance .split (11*m) z hz (missing L P j)
  have hc := row_charge .split P hz j
  have hl : Permits a 25670 := by
    intro _
    change ((25670:ℕ):ℝ)*z < 1
    norm_num
    linarith
  have hs := h.star_rank (layout_fits hp) (hc.private_star ha) hl 0
  have he := (h.frame_near _ (hc.private_base ha) 0).rev.lower_rank (hp.proj _) (hl.lower
    (by decide : 21 ≤ 25670))
  change ((P (testSite u)).rank:ℝ) ≤ (Q.base (some u) 0).rank + a.charge 21 at he
  change |((Q.base (some u) 0).rank:ℝ)-m| ≤ 2*a.charge 25670 at hs
  have hn := (abs_le.mp hs).2
  norm_num [a,Allowance.charge,localAllowance] at he hn
  exact_mod_cast (show ((P (testSite u)).rank:ℝ) ≤ m + 51361*(missing L P j:ℝ) by linarith)

theorem data_rank {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/32768) (j : J) :
    (X j).rank ≤ m + 51362*missing L P j := by
  have hm : 10*z < 1 := by linarith
  obtain ⟨Q,hq⟩ := choose_repairs (layout_fits (sharp_control h)) hm
  have hu := trial_rank hq (sharp_control h) hz ht (active_w L j)
  have hv := substitute_loss h hm j
  unfold Wnode at hv
  omega

end BoundaryDomains.Compiler
