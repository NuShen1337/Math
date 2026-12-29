import Theoretical.Inverse.ClockProgram.AccountLower
import Paper.Inverse.Discount.ClockBound
import Theoretical.Inverse.ClockProgram.InitialError
import Theoretical.Inverse.ClockProgram.PriceIndex

/-! # Lower bound for the finite polynomial list from a tested trajectory -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

variable [Fintype V] [Fintype I] [Fintype J] {u : ℕ → ℝ}

theorem program_charge (m : Metric D) (g : Prepared D f) (hu : UnitStream u)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1) (hk : 64 ≤ (k:ℝ)) (hs : ratio p*k ≤ 1/2)
    (hpay : ∀ r, 0 ≤ r → Snapshot D M r (trajectory f) →
      ∀ t, D.rk (trajectory f t M.pay) ≤ u t + (k:ℝ)^(t+1)*r) :
    2 + debit p u ≤ ∑ j, D.rk (value f (costs M p k j)) := by
  have hr := wire_nonneg D M p f
  have h := tested_cost D M p f
  have l := h.law m g hr hp hp'
  have he := l.clock_bound hk hs hu (h.compl M.pay) (m.one_less (g _).1)
    (m.one_less_adj (g _).2) (hpay _ hr (h.snapshot l))
  rw [cost_sum]
  linarith only [he,g.price m M]

theorem program_lower (m : Metric D) {Y : Bool × Code V → R} (g : ∀ i, Y i ∈ unitary R)
    (hu : UnitStream u) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (hk : 64 ≤ (k:ℝ)) (hs : ratio p*k ≤ 1/2)
    (hpay : ∀ r, 0 ≤ r → Snapshot D M r (trajectory (joinPair Y)) →
      ∀ t, D.rk (trajectory (joinPair Y) t M.pay) ≤ u t + (k:ℝ)^(t+1)*r) :
    2 + debit p u ≤ ∑ j, D.rk (value Y (program M p k j)) := by
  simp only [program,value_pair]
  exact program_charge m (m.paired g) hu hp hp' hk hs hpay

end BoundaryDomains.Controller
