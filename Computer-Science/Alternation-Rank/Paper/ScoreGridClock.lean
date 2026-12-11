import Paper.ScoreGrid
import Paper.ScoreCompare
import Theoretical.Machines.BitOracle.BitChecks

namespace NPOracle.ScoreGrid

open BitEmit ProjectionBucket

variable {X : Type} {s : X → List Bool} {n k i j a : X → Nat}

theorem threshold_le {k j a : Nat} (hk : 0 < k) :
    threshold k j ≤ a ↔ (2*k+1)^j ≤ (a+1)*(2*k)^j := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_threshold hk, not_lt]

/-- One extra bit accommodates the increment, including an all-ones score. -/
theorem threshold_check (hn : Counts s n) (hk : Counts s k) (hj : Counts s j)
    (pos : ∀ x, 0 < k x) (ha : Writes s (fun x => lowBits (n x) (a x)))
    (fit : ∀ x, a x < 2 ^ n x) :
    Checks s (fun x => threshold (k x) (j x) ≤ a x) := by
  let w := fun x => n x + (2*k x+1)*j x + 1
  have hd := (Counts.constant s 2).mul hk
  have hu := hd.add (Counts.constant s 1)
  have hw : Counts s w := (hn.add (hu.mul hj)).add (Counts.constant s 1)
  have num := power_writer hw hj (lowBits_of_counts hw hu)
  have den := power_writer hw hj (lowBits_of_counts hw hd)
  have inc := sum_writer hw (lowBits_resize hw ha fit)
    (lowBits_of_counts hw (Counts.constant s 1))
  have bound (x) : (2*k x+1)^j x ≤ 2^((2*k x+1)*j x) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have left (x) : (2*k x+1)^j x < 2^w x :=
    (bound x).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold w; omega))
  have right (x) : (a x+1)*(2*k x)^j x < 2^w x := by
    refine (Nat.mul_le_mul (fit x) ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (bound x))).trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold w; omega)
  exact (lowBits_le num (product_writer hw inc den) left right).check fun x =>
    decide_eq_true_iff.trans (threshold_le (pos x)).symm

theorem threshold_mono {k : Nat} (hk : 0 < k) : Monotone (threshold k) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [le_threshold hk, pow_succ, pow_succ, ← mul_assoc]
  have h := (le_threshold (j := j) hk).mp le_rfl
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 2*k)).trans_le
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- Repeated rounded values can only occur below the denominator. -/
private theorem strict_step {k j : Nat} (hk : 0 < k) (h : 2*k ≤ threshold k j) :
    threshold k j < threshold k (j+1) := by
  rw [Nat.lt_iff_add_one_le, le_threshold hk, pow_succ, pow_succ,
    ← mul_assoc, mul_right_comm]
  have he : (threshold k j+1)*(2*k) ≤ threshold k j*(2*k+1) := by
    rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega
  have hb := (le_threshold (j := j) hk).mp le_rfl
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ he
    _ = threshold k j * (2*k)^j * (2*k+1) := mul_right_comm _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_right hb (by positivity)

private theorem unary_check (hk : Counts s k) (hj : Counts s j)
    (pos : ∀ x, 0 < k x) (ha : Counts s a) :
    Checks s (fun x => threshold (k x) (j x) ≤ a x) :=
  threshold_check ha hk hj pos (lowBits_of_counts ha ha) fun _ => Nat.lt_two_pow_self

/-- Test the exact rounded order, including ties between different indices. -/
theorem compare_check (hk : Counts s k) (hi : Counts s i) (hj : Counts s j)
    (pos : ∀ x, 0 < k x) :
    Checks s (fun x => threshold (k x) (i x) ≤ threshold (k x) (j x)) := by
  let d := fun x => 2*k x
  have hd : Counts s d := (Counts.constant s 2).mul hk
  have small := unary_check hk hi pos hd
  have rows := Checks.all hd (fun x t =>
    threshold (k x) (j x) ≤ t.val → threshold (k x) (i x) ≤ t.val)
    ((unary_check (hk.row d) (hj.row d) (fun z => pos z.1) (Counts.column s d)).imp
      (unary_check (hk.row d) (hi.row d) (fun z => pos z.1) (Counts.column s d)))
  refine ((hj.check_lt hi).imp (small.and rows)).congr fun x => ?_
  constructor
  · intro h
    by_cases he : j x < i x
    · obtain ⟨_,all⟩ := h he
      by_cases lt : threshold (k x) (j x) < d x
      · exact all ⟨_,lt⟩ le_rfl
      · exact (h he).1.trans (Nat.le_of_not_gt lt)
    · exact threshold_mono (pos x) (Nat.le_of_not_gt he)
  · intro h he
    have lt : threshold (k x) (j x) < d x := by
      by_contra! hn
      exact (strict_step (pos x) hn).not_ge ((threshold_mono (pos x) he).trans h)
    exact ⟨h.trans lt.le,fun _ ht => h.trans ht⟩

end NPOracle.ScoreGrid
