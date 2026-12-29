import Theoretical.Inverse.Averages.MeanWire
import Theoretical.Inverse.Division.WeightedCount

/-! # Charging each mixed node only once -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem count_small_factor (A : Square d) {c : ℂ} (hc : ‖c‖ ≤ 1) (ht : 0 ≤ t) :
    badCount (c • A) t ≤ badCount A t := by
  exact (badCount_mono _ (mul_nonneg (norm_nonneg _) ht)
    (mul_le_of_le_one_left ht hc)).trans (badCount_scalar_le A c ht)

theorem count_half (A B : Square d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    badCount (half A B) (s+t) ≤ badCount A s + badCount B t := by
  refine (count_small_factor _ ?_ (add_nonneg hs ht)).trans (badCount_add A B hs ht)
  norm_num

theorem count_expand (A : Square d) {c : ℂ} (hc : 1 ≤ ‖c‖) (ht : 0 ≤ t) :
    badCount A t ≤ badCount (c • A) t := by
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hc).ne'
  rw [← badCount_scalar A hn ht]
  exact badCount_mono _ ht (le_mul_of_one_le_left ht hc)

theorem half_sub (P Q A B : Square d) : half P Q - half A B = half (P-A) (Q-B) := by
  unfold half
  rw [← smul_sub]
  congr 1
  abel

theorem count_branch (Z P Q A B : Square d) {a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    badCount (Z - half A B) (t+(a+b)) ≤ badCount (localError Z P Q) t +
      (badCount (P-A) a + badCount (Q-B) b) := by
  rw [← sub_add_sub_cancel Z (half P Q) (half A B),half_sub]
  exact (badCount_add _ _ ht (add_nonneg ha hb)).trans
    (Nat.add_le_add (count_expand _ (by norm_num) ht) (count_half _ _ ha hb))

theorem tree_charge (r : Tree V) (X : Table V d) (Y : Table r.network.Aux d) (ht : 0 ≤ t) :
    badCount (r.network.read X Y - r.value X) (r.count*t) ≤ r.network.charge X Y t := by
  induction r with
  | leaf p =>
    simp only [Tree.network] at Y ⊢
    rw [Tree.value,pure_read p X Y,sub_self,Tree.count,Nat.cast_zero,zero_mul,
      badCount_zero (by simp)]
    exact Nat.zero_le _
  | node l r hl hr =>
    simp only [Tree.network] at Y ⊢
    obtain ⟨A,U,Z,rfl⟩ := branch_decompose l.network r.network Y
    rw [branch_read,branch_charge,Tree.count,Tree.value,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      show (1+(l.count:ℝ)+r.count)*t = t+(l.count*t+r.count*t) by ring]
    exact (count_branch _ _ _ _ _ ht (by positivity) (by positivity)).trans
      (Nat.add_le_add_left (Nat.add_le_add (hl U) (hr Z)) _)

end BoundaryDomains.Short
