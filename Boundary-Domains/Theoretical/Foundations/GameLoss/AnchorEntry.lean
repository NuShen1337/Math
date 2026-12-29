import Theoretical.Foundations.GameLoss.EnergyRecord
import Theoretical.Foundations.GameLoss.CostComparison

/-! # A forbidden diagonal answer is tested against the extra question -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem anchor_edge (h : Fits F G.graph.Adj z L) (hr : Patched L N z)
    (ht : G.rejects x x a a) :
    pair (N x a) (L none) ≤ 3*(energy (N x a-answers L x a) + (d:ℝ)*z^2) := by
  have hp : IsProjection (answers L x a) := h.proj _
  have hq := h.proj none
  have he : ‖answers L x a * L none‖ ≤ z := h.edge _ _ (Arena.diagonal_edge ht)
  have hm := port_overlap ((hr.row x).proj a) hq hp hq
  rw [sub_self,(energy_zero _).mpr rfl,add_zero] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (raw_edge hp hq he))
    (by norm_num))

theorem anchor_entry (h : Fits F G.graph.Adj z L) (hr : Patched L N z) (hf : Filled N M K)
    (ht : 0 < G.weight x x) (a : Fin n) :
    G.cost M x x a a ≤ pair (N x a) (1-L none) + pair (K x a) 1 +
      3*(energy (N x a-answers L x a) + (d:ℝ)*z^2) := by
  have hp := (hr.row x).proj a
  have hq := (hf.output.clique x).proj a
  rw [Arena.cost]
  split
  · rename_i hb
    have he : (M x a * M x a).trace.re = pair (M x a) 1 := by
      rw [hq.idem,pair_as_trace hq,Matrix.mul_one]
    rw [he,hf.add x a,Bounds.pair_comm,pair_add,Bounds.pair_comm _ (N x a),
      Bounds.pair_comm _ (K x a),pair_sub]
    linarith [anchor_edge h hr (x := x) (a := a) ⟨ht,hb⟩]
  · have hl := overlap_nonneg hp (complement (h.proj none))
    have hm := overlap_nonneg (hf.proj x a) (projection_one _)
    exact add_nonneg (add_nonneg hl hm) (mul_nonneg (by norm_num)
      (add_nonneg (energy_nonneg _) (by positivity)))

end BoundaryDomains.Saturation
