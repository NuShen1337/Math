import Theoretical.Inverse.StackClock.RegistersNext
import Theoretical.Inverse.StackClock.BoundaryCost
import Theoretical.Inverse.StackClock.StepClock

/-! # Cutoff cost of each physical clock residual -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem count_from_rank (X : Square d) (hs : 0 ≤ s) :
    badCount X s ≤ X.rank := by
  rw [← badCount_at_zero X]
  exact badCount_mono _ le_rfl hs

theorem built_shift (p : ℚ) (d n : ℕ) (hn : 0 < n) (q i : Bool) :
    ((stack p d n).H*(if q then (stack p d n).tail i else (stack p d n).head i) -
      if q then (p:ℂ) • ((stack p d n).tail i*(stack p d n).H) else (stack p d n).head i).rank ≤ d := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    cases q
    · simp only [Bool.false_eq_true,↓reduceIte,stack,initial_clock,sub_self,rank_zero,
        Nat.zero_le]
    · exact failed_clock p d n i

variable {Z' : ℕ → Table V d} (P X Y : Square (size d n))

theorem Window.each_cost (p : ℚ) (h : Window F M u n s r Z') (hn : 0 < n) (hs : 0 ≤ s)
    (j : Wire V I J) : badCount (value (assembled p Z' n P X Y) (wiring M p j)) s ≤ 2*d := by
  have fr := stack_frame p F d n
  have hz : badCount (0:Square (size d n)) s=0 := badCount_zero (by rw [norm_zero]; exact hs)
  rcases j with i|j|i|q|⟨i,j⟩|⟨q,i⟩
  · rw [badCount_zero (h.first_term P X Y p hn i)]
    exact Nat.zero_le _
  · rw [wire_step,h.paired]
    exact levels_error (M.step j) (fun t => combine (Z' t) (Z' (t+1))) n hs
      (fun t ht => h.next t ht j)
  · rw [h.commutes,hz]; exact Nat.zero_le _
  · rw [wire_iso]
    have he : pull (fun i => assembled p Z' n P X Y (column q i)) 1=1 := by
      cases q
      · exact fr.left
      · exact fr.right
    rw [he,sub_self,hz]
    exact Nat.zero_le _
  · rw [wire_row,split_assembled,fr.rows,sub_self,hz]
    exact Nat.zero_le _
  · rw [wire_clock,split_assembled]
    refine (count_from_rank _ hs).trans (le_trans ?_ (Nat.le_mul_of_pos_left d (by decide : 0 < 2)))
    cases q
    · exact built_shift p d n hn false i
    · exact built_shift p d n hn true i

end BoundaryDomains.Controller
