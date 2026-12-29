import Statement.Inverse.CounterCode.CertIndex

/-! # The index in an ordered finite set counts its predecessors -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ}
  {w w' : List Action}

open Payment

theorem fin_count (a : Fin n) : (∑ i : Fin n, if i < a then 1 else 0 : ℕ)=a.val := by
  have he : (range n).filter (fun i => i<a.val) = range a.val := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [show (∑ i : Fin n, if i < a then 1 else 0 : ℕ)=
    ∑ i ∈ range n, if i<a.val then 1 else 0 from
      Fin.sum_univ_eq_sum_range (fun i => if i<a.val then 1 else 0) n]
  rw [← card_filter,he,card_range]

theorem order_count {A : Type} [LinearOrder A] (S : Finset A) (a : S) :
    (∑ i : S, if i.val<a.val then 1 else 0 : ℕ)=(sortedSlots S a).val := by
  let e := (S.orderIsoOfFin rfl).symm
  calc
    _ = ∑ i : S, if e i < e a then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      simp only [e.lt_iff_lt]
      rfl
    _ = ∑ i : Fin S.card, if i < e a then 1 else 0 :=
      e.toEquiv.sum_comp (fun i => if i<e a then 1 else 0)
    _ = _ := fin_count _

end BoundaryDomains.Counter
