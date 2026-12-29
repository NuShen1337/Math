import Theoretical.Inverse.Pullback.PullEnergy

/-! # The one-step inequality before discounting rank errors -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.row_energy (h : Law D s r W) (hu : Bound D c X) (hv : Bound D c (star X))
    (hc : 1 ≤ c) (i : Bool) :
    energy D (W.H*X*W.head i)+energy D (W.H*X*W.tail i) ≤ energy D (W.H*X)+6*c^2*r := by
  have he := h.row i i
  simp only [slot,↓reduceIte] at he
  apply h.metric.row he (h.top i).1 (h.top i).2 (h.bot i).1 (h.bot i).2 _ _ hc
  · simpa only [one_mul] using h.size.mul hu
  · rw [star_mul,h.adj]
    simpa only [mul_one] using hv.mul h.size

theorem Law.energy_step (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H))
    (hu : Bound D c X) (hv : Bound D c (star X)) (hc : 1 ≤ c) :
    energy D (pull W.head X)+s^2*energy D (W.H*pull W.tail X) ≤
      2*energy D (W.H*X)+204*c^2*r+16*c*(2*x+7*r) := by
  linarith only [h.head_energy hx hu hv hc,h.tail_energy hx hu hv hc,
    h.row_energy hu hv hc false,h.row_energy hu hv hc true]

end BoundaryDomains.Controller
