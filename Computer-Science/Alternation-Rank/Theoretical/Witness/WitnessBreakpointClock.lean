import Theoretical.Witness.WitnessBreakpointIntervals
import Paper.ScoreCompare

namespace NPOracle.WitnessBreakpoint

open BitEmit ProjectionBucket

variable {X : Type} {s : X → List Bool} {n a b : X → Nat}

private theorem modular (n a : Nat) : lowBits n (a % 2 ^ n) = lowBits n a := by
  unfold lowBits
  apply congrArg List.ofFn
  funext i
  simp [Nat.testBit_mod_two_pow,i.isLt]

/-- Saturating subtraction on fixed-width, least-significant-bit-first words. -/
theorem sub_bits (hn : Counts s n)
    (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x)))
    (fa : ∀ x, a x < 2 ^ n x) (fb : ∀ x, b x < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (a x - b x)) := by
  have inv : Writes s (fun x => lowBits (n x) (2 ^ n x - (b x + 1))) := by
    unfold lowBits
    apply Writes.digits hn
    have col := Counts.column s n
    have bit := low_digit (hb.row n) (fun z => z.2) col
    exact bit.not.same fun z => by
      rw [Nat.testBit_two_pow_sub_succ (fb z.1)]
      simp [z.2.isLt]
  have diff := sum_writer hn (sum_writer hn ha inv) (lowBits_of_counts hn (Counts.constant _ 1))
  refine (Writes.branch (lowBits_lt ha hb fa fb) (zero_writer hn) diff).eq fun x => ?_
  simp only [decide_eq_true_eq]
  split
  next h => rw [Nat.sub_eq_zero_of_le h.le]
  next h =>
    have := fa x
    have := fb x
    rw [show a x + (2 ^ n x - (b x + 1)) + 1 = (a x - b x) + 2 ^ n x by omega,
      ← modular, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- All arithmetic is binary. Two guard bits above the position width
suffice, including for the full-span mask. -/
theorem breakpoint_clock (hn : Counts s n) (r : X → Rotation)
    (ha : Writes s (fun x => lowBits (n x) (r x).a))
    (hm : Writes s (fun x => lowBits (n x) (r x).m))
    (hu : Writes s (fun x => lowBits (n x) (r x).u))
    (hd : Writes s (fun x => lowBits (n x) (r x).d))
    (fit : ∀ x, 2 * ((r x).a + 1) < 2 ^ n x)
    (j : X → Nat) (hj : Writes s (fun x => lowBits (n x) (j x)))
    (fj : ∀ x, j x < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (r x).count) ∧
    Writes s (fun x => lowBits (n x) ((r x).pick (j x))) ∧
    Tests s (fun x => (r x).prediction 0) := by
  have fa (x) : (r x).a + 1 < 2 ^ n x := by have := fit x; omega
  have fm (x) : (r x).m < 2 ^ n x := by have := (r x).period; have := fa x; omega
  have fu (x) := Nat.lt_trans (r x).offset (fm x)
  have fd (x) := Nat.lt_of_le_of_lt (r x).span (fm x)
  have one := lowBits_of_counts hn (Counts.constant _ 1)
  have endp := sum_writer hn ha one
  have mid := sub_bits hn hm hu fm fu
  have fm' (x) : (r x).mid < 2 ^ n x := lt_of_le_of_lt (Nat.sub_le _ _) (fm x)
  have delta := sub_bits hn hd hu fd fu
  have lo : Writes s (fun x => lowBits (n x) (r x).lo) := by
    have cmp := lowBits_lt one delta (fun x => by have := fa x; omega)
      (fun x => lt_of_le_of_lt (Nat.sub_le _ _) (fd x))
    refine (Writes.branch cmp delta one).eq fun x => ?_
    simp only [Rotation.lo,decide_eq_true_eq]
    split <;> congr 1 <;> omega
  have total := sum_writer hn mid hd
  have hi : Writes s (fun x => lowBits (n x) (r x).hi) := by
    have cmp := lowBits_lt endp total fa (fun x => by
      have := fit x
      have := (r x).period
      have := (r x).span
      omega)
    refine (Writes.branch cmp endp total).eq fun x => ?_
    simp only [Rotation.hi,Rotation.mid,decide_eq_true_eq]
    split <;> congr 1 <;> omega
  have first := sub_bits hn mid lo fm' (fun x => by
    have := fa x
    have := fd x
    unfold Rotation.lo
    omega)
  have last := sub_bits hn endp hi fa (fun x => lt_of_le_of_lt (min_le_left _ _) (fa x))
  have ff (x) : (r x).mid - (r x).lo < 2 ^ n x := lt_of_le_of_lt (Nat.sub_le _ _) (fm' x)
  refine ⟨sum_writer hn first last,?_,?_⟩
  · have cmp := lowBits_lt hj first fj ff
    have offset := sub_bits hn hj first fj ff
    refine (Writes.branch cmp (sum_writer hn lo hj) (sum_writer hn hi offset)).eq fun x => ?_
    simp only [Rotation.pick,Rotation.mid,decide_eq_true_eq]
    by_cases h : j x < (r x).m - (r x).u - (r x).lo <;> simp [h]
  · have nz (x) : 0 < n x := by
      by_contra! h
      have hh := fit x
      rw [show n x = 0 by omega,pow_zero] at hh
      omega
    have bit := low_digit hu (fun x => ⟨0,nz x⟩) (Counts.constant s 0)
    refine ((lowBits_lt hu hd fu fd).and bit.not).same fun x => ?_
    rw [Rotation.initial]
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit_zero]

end NPOracle.WitnessBreakpoint
