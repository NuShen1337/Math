import Paper.Inverse.RateGraph.ScaleRead
import Paper.Inverse.RateGraph.ScaleWrite
import Paper.Inverse.Assembly.Transfer

/-! # Cubic conversion and field change preserve both comparison constants -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem graph_orders (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      ∃ d : ℕ, Minimum F A.Adj z (↑(q+l:ℕ)) d ∧
        a*size u (h/p:ℝ) z ≤ (d:ℝ) ∧ (d:ℝ) ≤ b*size u (h/p:ℝ) z := by
  have hs : 0 < (h:ℝ)/p := by positivity
  obtain ⟨a,ha,hr⟩ := graph_read hh hp hg
  obtain ⟨b,hb,hw⟩ := graph_write hh hp hg
  obtain ⟨c,hc,hc'⟩ := size_scale u hs hx.factor
  obtain ⟨e,he,he'⟩ := size_divide u hs (by norm_num : (0:ℝ) < 2)
  refine ⟨1/(c*a),2*b*e,by positivity,by positivity,?_⟩
  filter_upwards [Joint.positive,Joint.small hx.radius,hc',he',
    (Joint.scale_window hx.factor).eventually (hr.and hw),
    (Joint.divide_window (by norm_num : (0:ℝ) < 2)).eventually hw]
    with z hz hδ hc₀ he₀ hi hj F
  obtain ⟨D,hD,_⟩ := hi.2
  obtain ⟨m,_,hm⟩ := hD.exists_minimum
  obtain ⟨i,hi',hi₀⟩ := hj
  obtain ⟨d,hd,h₁,h₂⟩ := hx.minimum F (by positivity) (half_lt_self hz) hδ hm hi'
  rw [Nat.cast_add]
  refine ⟨d,hd,?_,?_⟩
  · rw [one_div,inv_mul_le_iff₀ (by positivity),mul_assoc]
    refine hc₀.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact (hi.1 m hm.hit).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) ha.le)
  · have ht := hi₀.trans (mul_le_mul_of_nonneg_left he₀ hb.le)
    have h₃ : (d:ℝ) ≤ (i:ℝ)+i := by exact_mod_cast h₂
    linarith

end BoundaryDomains.Rates
