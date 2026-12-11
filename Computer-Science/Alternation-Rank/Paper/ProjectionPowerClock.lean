import Paper.ProjectionProduct
import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Machines.BitOracle.BitTableSearch

namespace NPOracle.ProjectionBucket

open BitEmit

variable {X : Type} {s : X → List Bool} {n a k m : X → Nat}

theorem lowBits_resize (hm : Counts s m)
    (ha : Writes s (fun x => lowBits (n x) (a x))) (fit : ∀ x, a x < 2 ^ n x) :
    Writes s (fun x => lowBits (m x) (a x)) := by
  unfold lowBits
  apply Writes.digits hm
  refine ((ha.row m).bit (Counts.column s m)).same fun z => ?_
  by_cases h : z.2.val < n z.1
  · simp [lowBits,h]
  · have small := (fit z.1).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
    simp [lowBits,h,Nat.testBit_lt_two_pow small]

theorem two_pow_writer (hn : Counts s n) (hm : Counts s m) :
    Writes s (fun x => lowBits (n x) (2 ^ m x)) := by
  unfold lowBits
  apply Writes.digits hn
  exact ((hm.row n).equal (Counts.column s n)).same fun z => Nat.testBit_two_pow.symm

theorem power_writer (hn : Counts s n) (hk : Counts s k)
    (ha : Writes s (fun x => lowBits (n x) (a x))) :
    Writes s (fun x => lowBits (n x) (a x ^ k x)) := by
  refine Writes.boundedSteps hk hn (fun x i => lowBits (n x) (a x ^ i)) ?_ ?_
    (fun x i _ => by simp [lowBits])
  · simpa using two_pow_writer hn (Counts.constant _ 0)
  · intro u src _ old
    refine (product_writer (hn.pull Sigma.fst src) old (ha.pull Sigma.fst src)).eq fun z => ?_
    rw [pow_succ]

theorem lowBits_eq_iff {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    lowBits n a = lowBits n b ↔ a = b := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_,by rintro rfl; rfl⟩
  by_cases hi : i < n
  · exact congrFun (List.ofFn_injective h) ⟨i,hi⟩
  · have le : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le le),Nat.testBit_lt_two_pow (hb.trans_le le)]

theorem power_le_clock (hn : Counts s n) (hk : Counts s k) (hm : Counts s m)
    (ha : Writes s (fun x => lowBits (n x) (a x))) (fit : ∀ x, a x < 2 ^ n x) :
    Tests s (fun x => decide (a x ^ k x ≤ 2 ^ m x)) := by
  let w := fun x => n x * k x + m x + 1
  have hw : Counts s w := ((hn.mul hk).add hm).add (Counts.constant _ 1)
  have power := power_writer hw hk (lowBits_resize hw ha fit)
  have full (x) : a x ^ k x < 2 ^ w x := by
    refine (Nat.pow_le_pow_left (fit x).le (k x)).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold w; omega)
  have bound (x) : 2 ^ m x < 2 ^ w x :=
    Nat.pow_lt_pow_right (by decide) (by unfold w; omega)
  have short : Writes s (fun x => lowBits (m x) (a x ^ k x % 2 ^ m x)) := by
    refine (lowBits_resize hm power full).eq fun x => ?_
    unfold lowBits
    congr 1
    funext i
    simp [i.isLt]
  have rem (x) : a x ^ k x % 2 ^ m x < 2 ^ m x := Nat.mod_lt _ (Nat.two_pow_pos _)
  have lt := (lowBits_resize hw short rem).equalWord power
  have eq := power.equalWord (two_pow_writer hw hm)
  refine (lt.or eq).same fun x => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.or_eq_true,decide_eq_true_eq,lowBits_eq_iff ((rem x).trans (bound x)) (full x),
    lowBits_eq_iff (full x) (bound x)]
  constructor
  · rintro (h|h)
    · exact h.ge.trans (rem x).le
    · exact h.le
  · intro h
    exact h.lt_or_eq.imp_left Nat.mod_eq_of_lt

end NPOracle.ProjectionBucket
