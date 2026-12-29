import Paper.Inverse.RateClock.ClockFloor
import Theoretical.Inverse.RateLaw.Distortion
import Statement.Inverse.Realization.OrderData

/-! # The full-score lower estimate after program compilation -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem graph_read (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∀ d : ℕ, Reaches .complex G.Adj z q d → size u (h/p:ℝ) z ≤ a*d := by
  have hK := zero_lt_one.trans_le hg.factor
  obtain ⟨a,ha,hs⟩ := clock_floor u hh hp
  obtain ⟨b,hb,ht⟩ := size_scale u (by positivity : 0 < (h:ℝ)/p) hK
  refine ⟨b*a,by positivity,?_⟩
  filter_upwards [Joint.positive,Joint.small hg.radius,ht,(Joint.scale_window hK).eventually hs]
    with z hz he hx hy d hd
  obtain ⟨i,hi,hd',hi'⟩ := hg.read hz.le he hd
  have h₁ : (i:ℝ) ≤ d := by exact_mod_cast (by omega : i ≤ d)
  rw [mul_assoc]
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
  exact (hy .complex i hi hi').trans (mul_le_mul_of_nonneg_left h₁ ha.le)

end BoundaryDomains.Rates
