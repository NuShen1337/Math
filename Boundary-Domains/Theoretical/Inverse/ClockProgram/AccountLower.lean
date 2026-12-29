import Theoretical.Inverse.ClockProgram.TranslateClock
import Theoretical.Inverse.Discount.PriceCore

/-! # Paying for the selected output with one rank and a commutator -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

theorem Metric.one_less (m : Metric D) (h : Bound D 1 A) : Bound D 4 (1-A) := by
  rw [sub_eq_add_neg]
  exact ((Bound.one D).add m h.neg).mono m (by norm_num)

theorem Metric.one_less_adj (m : Metric D) (h : Bound D 1 (star A)) :
    Bound D 4 (star (1-A)) := by rw [star_sub,star_one]; exact m.one_less h

theorem Prepared.price (g : Prepared D f) (m : Metric D) (M : Local V I J) :
    2 + energy D ((split f).H*(1-f (letter M.pay))) ≤ recordCost D M f := by
  refine m.ledger_bound (g.dial_bound m) ?_ (m.one_less (g _).1) (m.one_less_adj (g _).2)
    (g _).1 (g _).1 (g _).1
  rw [m.dial_adj]
  exact g.dial_bound m

end BoundaryDomains.Controller
