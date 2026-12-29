import Paper.Inverse.RateGraph.ZeroGraph
import Statement.Inverse.RateLaw.ShapeCost
import Paper.Inverse.RateGraph.LevelGraph
import Paper.Inverse.RateGraph.FullGraph

/-! # The cheaper of a strict approximant and a positive-window full score -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem joint_law (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) :
    Law A (q+l) (size u (h/p:ℝ)) := by
  have hm := zero_lt_one.trans (radix_large hh)
  obtain ⟨a,b,ha,hb,hs⟩ := graph_orders hh hp hg hx
  refine ⟨graph_endpoints hh hp hg hx,graph_missing hh hp hg hx,
    a,b,704*radix h,ha,hb,by positivity,fun F ε => strict_cost (t:=ε) hh hp hg hx F,?_⟩
  filter_upwards [Joint.positive,hs] with z hz he F
  obtain ⟨d,hd,hl,hu⟩ := he F
  refine ⟨d,hd,hl,hu,?_⟩
  intro ε hε he'
  obtain ⟨m,hm',h₁⟩ := strict_cover hh hp hg hx F hε he'
  obtain ⟨D,hD,hi,hj⟩ := two_tolerance hd hε (hm'.relax hz.le le_rfl) h₁
  exact ⟨D,hD,(min_le_min_left _ hl).trans hi,hj.trans (min_le_min_left _ hu)⟩

end BoundaryDomains.Rates
