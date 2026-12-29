import Theoretical.Inverse.LocalEstimates.BasicErrors

/-! # Elementary comparisons of matrices of the same shape -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

theorem Near.refl (a : Allowance) (k : ℕ) (X : Block ℂ m n) : Near a k X X := by
  rw [Near,sub_self]
  exact small_zero _ _ _ _

theorem Near.weak (h : Near a k X Y) (he : k ≤ l) : Near a l X Y := by
  exact small.weaken h he

theorem Near.rev (h : Near a k X Y) : Near a k Y X := by
  simpa only [Near,neg_sub] using small.neg h

theorem Near.trans (h : Near a k X Y) (h' : Near a l Y Z) : Near a (k+l) X Z := by
  simpa only [Near,sub_add_sub_cancel] using small.add h h'

theorem Near.add {S T : Block ℂ m n} (h : Near a k X Y) (h' : Near a l S T) :
    Near a (k+l) (X+S) (Y+T) := by
  rw [Near,show X+S-(Y+T) = X-Y+(S-T) by abel]
  exact small.add h h'

theorem Near.scale (h : Near a k X Y) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Near a k (c • X) (c • Y) := by
  rw [Near,← smul_sub]
  exact small.scale h hc

theorem Near.neg (h : Near a k X Y) : Near a k (-X) (-Y) := by
  simpa using h.scale (c := -1) (by norm_num)

theorem Near.sub {S T : Block ℂ m n} (h : Near a k X Y) (h' : Near a l S T) :
    Near a (k+l) (X-S) (Y-T) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Near.sum {I : Type*} {T : Finset I} {G H : I → Block ℂ m n}
    (h : ∀ i ∈ T, Near a k (G i) (H i)) :
    Near a (T.card * k) (∑ i ∈ T, G i) (∑ i ∈ T, H i) := by
  induction T using Finset.induction_on with
  | empty => simpa using Near.refl a 0 (0 : Block ℂ m n)
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.succ_mul,Nat.add_comm]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

theorem Near.at_zero (h : Near a k X 0) : small a k X := by
  simpa only [Near,sub_zero] using h

theorem small.near (h : small a k X) : Near a k X 0 := by
  rwa [Near,sub_zero]

end BoundaryDomains.Gauge
