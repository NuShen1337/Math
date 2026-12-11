import Paper.ProjectionPowerClock

namespace NPOracle.ProjectionBucket

open BitEmit

variable {X : Type} {s : X → List Bool} {n a b : X → Nat}

theorem lowBits_of_counts (hn : Counts s n) (ha : Counts s a) :
    Writes s (fun x => lowBits (n x) (a x)) := by
  have one : Writes s (fun x => lowBits (n x) 1) := by
    simpa using two_pow_writer hn (Counts.constant _ 0)
  refine Writes.boundedSteps ha hn (fun x i => lowBits (n x) i) (zero_writer hn) ?_
    (fun _ _ _ => by simp [lowBits])
  intro u src _ old
  exact sum_writer (hn.pull Sigma.fst src) old (one.pull Sigma.fst src)

variable (ha : Writes s (fun x => lowBits (n x) (a x)))
  (hb : Writes s (fun x => lowBits (n x) (b x)))
  (fitA : ∀ x, a x < 2 ^ n x) (fitB : ∀ x, b x < 2 ^ n x)

include ha hb fitA fitB

/-- The carry from adding the bitwise complement of a to b records a strict
increase. The extra bit also makes the carry readable for zero-width scores. -/
theorem lowBits_lt : Tests s (fun x => decide (a x < b x)) := by
  have hn : Counts s n := ha.length.same fun x => by simp [lowBits]
  have wide := hn.add (Counts.constant s 1)
  have inv : Writes s (fun x => lowBits (n x + 1) (2 ^ n x - (a x + 1))) := by
    unfold lowBits
    apply Writes.digits wide
    let m := fun x => n x + 1
    have col := Counts.column s m
    have bit := low_digit ((lowBits_resize wide ha fitA).row m) (fun z => z.2) col
    exact ((col.lt (hn.row m)).and bit.not).same fun z =>
      (Nat.testBit_two_pow_sub_succ (fitA z.1) z.2.val).symm
  have add := sum_writer wide inv (lowBits_resize wide hb fitB)
  refine (low_digit add (fun x => Fin.last (n x)) hn).same fun x => ?_
  simp only [Fin.val_last]
  have l := fitA x
  have r := fitB x
  by_cases h : a x < b x
  · rw [decide_eq_true h]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by rw [pow_succ]; omega)
  · rw [decide_eq_false h]
    exact Nat.testBit_lt_two_pow (by omega)

theorem lowBits_le : Tests s (fun x => decide (a x ≤ b x)) :=
  (lowBits_lt hb ha fitB fitA).not.same fun x => Bool.eq_iff_iff.mpr (by simp)

theorem lowBits_eq : Tests s (fun x => decide (a x = b x)) :=
  (ha.equalWord hb).same fun x => by simp [lowBits_eq_iff (fitA x) (fitB x)]

end NPOracle.ProjectionBucket
