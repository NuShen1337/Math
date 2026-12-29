import Theoretical.Inverse.StackClock.AggregateCost
import Theoretical.Inverse.StackClock.DenomPrefix
import Theoretical.Inverse.StackClock.PileLimit

/-! # All unfinished tests fit the error budget -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable [Fintype I] [Fintype J] [Fintype V] {Z' : ℕ → Table V d}

theorem Window.paid (h : Window F M u n s r Z') (hu : UnitStream u)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (hn : 0 < n) (hd : 0 < d)
    (ha : ((↑((k+4000)*Fintype.card (Wire V I J)*2):ℝ)) ≤ 2^n*r)
    (hav : Factor.AverageOrder F m) (hm : 0 < m)
    (hc : CanPay F (missing (stack p d n).H (levels (fun t => Z' t M.pay) n))) :
    best F (program M p k) s ≤ 2+debit p u+r+r := by
  obtain ⟨P,X,Y,g⟩ := hc
  have hn' : 0 ≤ p := by exact_mod_cast hp.le
  have ho : p ≤ 1 := by exact_mod_cast hp'.le
  refine (execute_boxes hm hav (costs M p k) (size_pos hd n)
    (h.assembled_box hn' ho g) hs).trans ?_
  refine divide_price hd ha (h.total_cost k hn hs g) ?_
  rw [← g.cost]
  exact estimate_prefix hu hp hp' hd hr h.proj h.read

theorem Window.price (h : Window F M u n s r Z') (hu : UnitStream u)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (hn : 0 < n) (hd : 0 < d)
    (ha : ((↑((k+4000)*Fintype.card (Wire V I J)*2):ℝ)) ≤ 2^n*r)
    (hav : Factor.AverageOrder F m) (hm : 0 < m) :
    best F (program M p k) s ≤ 2+debit p u+r+r := by
  obtain ⟨l,hl,hc⟩ := h.clear (p:=p) (by exact_mod_cast hp.le) (by exact_mod_cast hp'.le)
  exact (h.amplified hl).paid hu hs hr hp hp' hn (Nat.mul_pos hd hl) ha hav hm hc

end BoundaryDomains.Controller
