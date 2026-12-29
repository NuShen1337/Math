import Theoretical.Inverse.Pullback.PullScale
import Theoretical.Inverse.Pullback.EnergyCompare

/-! # Energy contributed by the two columns -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Metric.column_cost {f : Bool → R} (m : Metric D) (hf : Acts D f)
    (hu : D.Close r (pull f 1) 1) (ha : Bound D (4*c) A) (hb : Bound D (4*c) (star A))
    (hc : 1 ≤ c) (h : ∀ i, D.Close x (X*f i) (f i*A)) :
    energy D A ≤ energy D (X*f false)+energy D (X*f true)+96*c^2*r+8*c*x := by
  have he (i) := m.compare (h i).symm ((hf i).1.mul ha)
  linarith only [he false,he true,m.column hf hu ha hb (by linarith)]

theorem Law.head_energy (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H))
    (hu : Bound D c X) (hv : Bound D c (star X)) (hc : 1 ≤ c) :
    energy D (pull W.head X) ≤
      energy D (W.H*X*W.head false)+energy D (W.H*X*W.head true)+96*c^2*r+8*c*(2*x+7*r) := by
  refine h.metric.column_cost h.top h.first (h.top.bound h.metric hu) ?_ hc (h.shift_head hx)
  rw [← pull_adj]
  exact h.top.bound h.metric hv

theorem Law.tail_energy (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H))
    (hu : Bound D c X) (hv : Bound D c (star X)) (hc : 1 ≤ c) :
    s^2 * energy D (W.H*pull W.tail X) ≤
      energy D (W.H*X*W.tail false)+energy D (W.H*X*W.tail true)+96*c^2*r+8*c*(2*x+7*r) := by
  rw [← h.metric.energy_scale]
  exact h.metric.column_cost h.bot h.second (h.discounted hu) (h.discounted_adjoint hv)
    hc (h.shift_tail hx)

end BoundaryDomains.Controller
