import Theoretical.Inverse.RateClock.PaddedListLaw

/-! # Error growth across the fixed sequence of binary comparisons -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem chain_error (a : Fin (h+1) → ℕ → ℝ)
    (he : ∀ i : Fin h, ∀ j, |a i.castSucc (j/2) - a i.succ j| ≤ 2*t) (i : Fin (h+1)) :
    ∀ j, |a 0 (j/2^i.val) - a i j| ≤ 2*i.val*t := by
  induction i using Fin.induction with
  | zero => intro j; simp
  | succ i ih =>
    intro j
    have hv := ih (j/2)
    rw [Fin.val_castSucc,Nat.div_div_eq_div_mul] at hv
    rw [Fin.val_succ,pow_succ',Nat.cast_add,Nat.cast_one]
    exact (abs_sub_le _ (a i.castSucc (j/2)) _).trans
      ((add_le_add hv (he i j)).trans (by linarith))

theorem chain_descent (a : Fin (h+1) → Fin d → ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a 0 i ∧ a 0 i ≤ 1)
    (he : ∀ i : Fin h, ∀ j, |outer (a i.castSucc) (j/2) - outer (a i.succ) j| ≤ 2*t)
    (hf : ∀ i, |a (Fin.last h) i - c*(a 0 i)^k| ≤ t) :
    Descent (radix h) d k c (error h t) (outer (a 0)) := by
  have hl (j : ℕ) := chain_error (fun i => outer (a i)) he (Fin.last h) j
  simp only [Fin.val_last] at hl
  refine ⟨outer_window _ ha,?_,?_⟩
  · intro j hj
    have hk := hl j
    rw [show outer (a (Fin.last h)) j = 1 by rw [outer,dite_eq_right hj.not_gt]] at hk
    unfold radix error
    linarith [(abs_le.mp hk).1]
  · intro j hj
    have hk := hl j
    have hv := hf ⟨j,hj⟩
    rw [show outer (a (Fin.last h)) j = a (Fin.last h) ⟨j,hj⟩ by rw [outer,dite_eq_left hj]] at hk
    rw [show outer (a 0) j = a 0 ⟨j,hj⟩ by rw [outer,dite_eq_left hj]]
    exact (abs_sub_le _ (a (Fin.last h) ⟨j,hj⟩) _).trans
      ((add_le_add hk hv).trans (by unfold error; linarith))

end BoundaryDomains.Rates
