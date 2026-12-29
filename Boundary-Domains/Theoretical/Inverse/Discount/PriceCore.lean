import Statement.Inverse.Discount.PriceData
import Theoretical.Inverse.Pullback.EnergyBound

/-! # The rank price dominates the trace for every assignment -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R]

theorem Metric.ledger_bound (m : Metric D)
    (h : Bound D 1 H) (h' : Bound D 1 (star H))
    (ha : Bound D 4 (1-A)) (ha' : Bound D 4 (star (1-A)))
    (hp : Bound D 1 P) (hx : Bound D 1 X) (hy : Bound D 1 Y) :
    2+energy D (H*(1-A)) ≤ ledger D H A P X Y := by
  have hf : Bound D 16 (Controller.missing H A) := by
    rw [Controller.missing,star_mul]
    convert (ha'.mul h').mul (h.mul ha) using 1
    norm_num
  have hb : Bound D 76 (bill H A P X Y) := by
    simp only [bill,sub_eq_add_neg]
    convert ((hf.add m hp.neg).add m ((hx.mul hy).add m (hy.mul hx).neg).neg) using 1
    norm_num
  have he := m.trace_cap hb
  have hh := m.trace_cap hp
  have hr := D.rank_nonneg (bill H A P X Y)
  rw [bill,map_sub,map_sub,map_sub,D.cyclic X Y,sub_self,sub_zero] at he
  unfold ledger bill energy
  unfold bill at hr
  unfold Controller.missing at he hr ⊢
  linarith

end BoundaryDomains.Controller
