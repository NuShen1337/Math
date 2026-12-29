import Statement.Inverse.CostSwitching.SwitchCosts
import Theoretical.Inverse.JointCosts.ProgramWindows
import Theoretical.Inverse.OrderWindow.ExactHeight

/-! # The upper window reaches the cap along powers of two -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

theorem CostLayer.hit (h : CostLayer L G q u v) (hz : 0 < z) :
    ∃ d, Reaches .complex G.Adj z q d := by
  obtain ⟨C,hC,he⟩ := h.upper
  obtain ⟨s,hs,hr⟩ := positive_interval he
  let t := min z s
  have ht : 0 < t := lt_min hz hs
  obtain ⟨n,hn⟩ := ((window_limit L).eventually (ge_mem_nhds (div_pos ht hC))).exists
  have hh := hr t ht (min_le_right _ _) (2^n) (by positivity)
    ((le_div_iff₀' hC).mp hn)
  exact ⟨_,widen hh (min_le_left _ _)⟩

theorem CostLayer.soft_value (h : CostLayer L G q u v) : soft .complex G.Adj = q := by
  obtain ⟨z,hz,hc⟩ := (positive.and h.cap).exists
  refine le_antisymm ((soft_le_envelope _ _ hz).trans hc) (le_soft fun t ht => ?_)
  obtain ⟨_,hd,P,hP,hs⟩ := h.hit ht
  exact hs.trans (hP.le_envelope hd)

end BoundaryDomains.Joint
