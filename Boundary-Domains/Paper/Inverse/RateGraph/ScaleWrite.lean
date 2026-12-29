import Paper.Inverse.RateLaw.UpperGauge
import Theoretical.Inverse.RateLaw.Distortion
import Statement.Inverse.Realization.OrderData

/-! # The full-score upper estimate after program compilation -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem graph_write (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, Reaches .complex G.Adj z q d ∧ (d:ℝ) ≤ a*size u (h/p:ℝ) z := by
  have hK := zero_lt_one.trans_le hg.factor
  obtain ⟨a,ha,hs⟩ := clock_ceiling u hh hp
  obtain ⟨b,hb,ht⟩ := size_divide u (by positivity : 0 < (h:ℝ)/p) hK
  refine ⟨11*a*b,by positivity,?_⟩
  filter_upwards [Joint.positive,Joint.small hg.radius,ht,(Joint.divide_window hK).eventually hs]
    with z hz he hx hy
  obtain ⟨d,hd,hz',hd'⟩ := hy .complex
  refine ⟨_,hg.write hz.le he hd hz',?_⟩
  have h₁ := hd'.trans (mul_le_mul_of_nonneg_left hx ha.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (11*a),mul_assoc 11]
  exact mul_le_mul_of_nonneg_left h₁ (by norm_num)

end BoundaryDomains.Rates
