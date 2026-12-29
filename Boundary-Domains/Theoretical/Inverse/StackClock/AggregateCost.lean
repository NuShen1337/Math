import Theoretical.Inverse.StackClock.StackPenalty
import Theoretical.Inverse.StackClock.FiniteSequence

/-! # The physical cutoff count, including every repeated clock equation -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable [Fintype V] [Fintype I] [Fintype J]

theorem cost_terms (k : ℕ) (M : Local V I J) (p : ℚ) (f : Table (Code V) d) (s : ℝ) :
    numerator (costs M p k) s f =
    2*badCount (1:Square d) s + (badCount (f coin) s +
      (40*badCount (value f (payment M)) s +
      (k+4000)*∑ j, badCount (value f (wiring M p j)) s)) := by
  have e : value f (.var coin)=f coin := rfl
  simp only [numerator,← matrix_value,Charges,Fintype.sum_sum_type,Fintype.sum_prod_type,
    costs,value_one,e,sum_const,card_univ,Fintype.card_bool,Fintype.card_fin,Fintype.card_unit,
    smul_eq_mul,one_mul]

theorem Window.total_cost (k : ℕ) {Z' : ℕ → Table V d} (h : Window F M u n s r Z')
    (hn : 0 < n) (hs : 0 ≤ s)
    {P X Y : Square (size d n)} (g : Receipt F (missing (stack p d n).H
      (levels (fun t => Z' t M.pay) n)) P X Y) :
    numerator (costs M p k) s (assembled p Z' n P X Y) ≤
    2*size d n + P.rank + ((k+4000)*Fintype.card (Wire V I J)*2)*d := by
  let f := assembled p Z' n P X Y
  have he : value f (payment M)=0 := by
    unfold f
    rw [value_payment,split_assembled,letter_read]
    exact g.bill_zero
  have ht : ∑ j, badCount (value f (wiring M p j)) s ≤ Fintype.card (Wire V I J)*(2*d) := by
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s:=univ) (f:=fun j => badCount (value f (wiring M p j)) s)
        (g:=fun _ => 2*d) fun j _ => h.each_cost P X Y p hn hs j)
  rw [cost_terms,he,badCount_zero (A:=(0:Square (size d n))) (by rwa [norm_zero]),mul_zero,zero_add]
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (count_le_size (1:Square (size d n)) s))
    (Nat.add_le_add (count_from_rank P hs) (Nat.mul_le_mul_left (k+4000) ht))).trans_eq (by ring)

end BoundaryDomains.Controller
