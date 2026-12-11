import Paper.ProjectionPowerClock
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace NPOracle.ProjectionBucket

open BitEmit

private def highPart (r i : Nat) := r / 2^i * 2^i

private theorem trial_fit {r i n : Nat} (fit : r < 2^n) (hi : i < n) :
    highPart r (i+1) + 2^i < 2^n := by
  have d : 2^(i+1) ∣ (2:Nat)^n := pow_dvd_pow 2 hi
  obtain ⟨q,hq⟩ := d
  have lt : r / 2^(i+1) < q := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [mul_comm,← hq])
  have h := Nat.mul_le_mul_right (2^(i+1)) lt
  rw [Nat.succ_mul, mul_comm q, ← hq, pow_succ 2 i] at h
  unfold highPart
  rw [pow_succ 2 i]
  have : 0 < (2:Nat)^i := by positivity
  omega

private theorem high_step (r i : Nat) :
    highPart r i = if highPart r (i+1) + 2^i ≤ r
      then highPart r (i+1) + 2^i else highPart r (i+1) := by
  let q := r / 2^(i+1)
  have lo : q * 2^(i+1) ≤ r := Nat.div_mul_le_self _ _
  have hi : r < (q+1) * 2^(i+1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self q)
  rw [Nat.add_mul,one_mul] at hi
  change r / 2^i * 2^i = if q * 2^(i+1) + 2^i ≤ r
    then q * 2^(i+1) + 2^i else q * 2^(i+1)
  rw [pow_succ, mul_comm (2^i) 2, ← mul_assoc] at lo hi ⊢
  split
  · have h : r / 2^i = q*2+1 := Nat.div_eq_of_lt_le
      (by simp only [Nat.add_mul,one_mul]; omega)
      (by simp only [Nat.add_mul,one_mul]; omega)
    rw [h, Nat.add_mul,one_mul]
  · have h : r / 2^i = q*2 := Nat.div_eq_of_lt_le lo (by rw [Nat.add_mul,one_mul]; omega)
    rw [h]

variable {X : Type} {s : X → List Bool} {n k m : X → Nat}

theorem root_writer_of_test (hn : Counts s n)
    (pos : ∀ x, k x ≠ 0) (fit : ∀ x, Nat.nthRoot (k x) (2 ^ m x) < 2 ^ n x)
    (test : ∀ {Y : Type} {t : Y → List Bool} (u : Y → X) (a : Y → Nat),
      Writes t (fun y => s (u y)) → Writes t (fun y => lowBits (n (u y)) (a y)) →
      (∀ y, a y < 2 ^ n (u y)) → Tests t (fun y => decide (a y ^ k (u y) ≤ 2 ^ m (u y)))) :
    Writes s (fun x => lowBits (n x) (Nat.nthRoot (k x) (2 ^ m x))) := by
  let r := fun x => Nat.nthRoot (k x) (2 ^ m x)
  let v := fun x j => lowBits (n x) (highPart (r x) (n x - j))
  have start : Writes s (fun x => v x 0) := by
    refine (zero_writer hn).eq fun x => ?_
    simp [v,highPart,r,Nat.div_eq_of_lt (fit x)]
  suffices Writes s (fun x => v x (n x)) from this.eq fun x => by simp [v,highPart,r]
  refine Writes.countdown hn v start ?_ (fun _ _ _ => by simp [v,lowBits])
  intro t src left old
  let i := fun z : Rows n => n z.1 - (z.2.val+1)
  have hi (z : Rows n) : i z < n z.1 := by unfold i; have := z.2.isLt; omega
  have eq (z : Rows n) : n z.1 - z.2.val = i z + 1 := by unfold i; have := z.2.isLt; omega
  have len := hn.pull Sigma.fst src
  have bit : Writes t (fun z => lowBits (n z.1) (2 ^ i z)) := by
    unfold lowBits
    apply Writes.digits len
    refine ((left.row _).equal (Counts.column t _)).same fun z => ?_
    change decide (i z.1 = z.2.val) = Nat.testBit (2 ^ i z.1) z.2.val
    by_cases h : i z.1 = z.2.val
    · simp [h,Nat.testBit_two_pow_self]
    · simp [h,Nat.testBit_two_pow_of_ne h]
  have trial := sum_writer len old bit
  have check := test Sigma.fst _ src trial (fun z => by
    rw [eq z]
    exact trial_fit (fit z.1) (hi z))
  refine (Writes.branch check trial old).eq fun z => ?_
  unfold v
  simp only [eq z, decide_eq_true_eq, ← Nat.le_nthRoot_iff (pos z.1)]
  change (if _ ≤ r z.1 then _ else _) = lowBits _ (highPart _ (i z))
  rw [high_step (r z.1) (i z)]
  split <;> rfl

/-- Greedily set bits from high to low, retaining a trial exactly when its
power fits. The fixed-width output is stored least significant bit first. -/
theorem root_writer (hn : Counts s n) (hk : Counts s k) (hm : Counts s m)
    (pos : ∀ x, k x ≠ 0) (fit : ∀ x, Nat.nthRoot (k x) (2 ^ m x) < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (Nat.nthRoot (k x) (2 ^ m x))) :=
  root_writer_of_test hn pos fit fun u _ src ha small =>
    power_le_clock (hn.pull u src) (hk.pull u src) (hm.pull u src) ha small

end NPOracle.ProjectionBucket

