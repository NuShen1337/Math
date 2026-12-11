import Theoretical.Witness.MultiRoundSimModel
import Paper.ScoreCompare
import Theoretical.Witness.WitnessBreakpointClock
import Paper.BalancedCapacity

namespace NPOracle.MultiRoundSim

open BitEmit ProjectionBucket SATQueryCertificate ThresholdEncoding TodaExistential.Timed

theorem balancedCapacity_step (r m : Nat) :
    batchSize (r + 1) m ≤ m ∧
    balancedCapacity (r + 1) m = (batchSize (r + 1) m + 1) * balancedCapacity r (m - batchSize (r + 1) m) := by
  let u := m / (r + 1)
  let v := m % (r + 1)
  have hdiv : (r + 1) * u + v = m := Nat.div_add_mod m (r + 1)
  have hv : v < r + 1 := Nat.mod_lt m (Nat.succ_pos r)
  have hpos : 0 < r + 1 := Nat.succ_pos r
  by_cases hv0 : v = 0
  · have hk : batchSize (r + 1) m = u := by simp [batchSize, u, v, hv0]
    have hle : u ≤ m := Nat.div_le_self m (r + 1)
    have hrem : m - u = r * u := by
      have : r * u + u = (r + 1) * u := by rw [Nat.succ_mul]
      omega
    refine ⟨hk ▸ hle, ?_⟩
    rw [hk, hrem]
    cases r with
    | zero =>
      simp only [balancedCapacity, Nat.zero_add, one_ne_zero,
        ↓reduceIte, u, v, hv0, Nat.sub_zero, pow_one, pow_zero, Nat.mul_one]
    | succ r =>
      have hr : 0 < r + 1 := Nat.succ_pos r
      have hd : (r + 1) * u / (r + 1) = u := Nat.mul_div_right u hr
      have hm : (r + 1) * u % (r + 1) = 0 := Nat.mul_mod_right (r + 1) u
      have e1 : balancedCapacity (r + 1 + 1) m = (u + 1) ^ (r + 1 + 1) := by
        change (u + 1) ^ (r + 1 + 1 - v) * (u + 2) ^ v = _
        simp [hv0]
      have e2 : balancedCapacity (r + 1) ((r + 1) * u) = (u + 1) ^ (r + 1) := by
        simp only [balancedCapacity, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hd, hm, Nat.sub_zero, pow_zero, Nat.mul_one]
      rw [e1, e2, pow_succ, Nat.mul_comm]
  · have hvpos : 0 < v := by omega
    have hk : batchSize (r + 1) m = u + 1 := by simp [batchSize, u, v, hvpos]
    have hle : u + 1 ≤ m := by
      have : r * u + u = (r + 1) * u := by rw [Nat.succ_mul]
      omega
    have hrpos : 0 < r := by omega
    have hrem : m - (u + 1) = r * u + (v - 1) := by
      have : r * u + u = (r + 1) * u := by rw [Nat.succ_mul]
      omega
    have hd : (r * u + (v - 1)) / r = u := by
      rw [Nat.mul_add_div hrpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hm : (r * u + (v - 1)) % r = v - 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hk ▸ hle, ?_⟩
    rw [hk, hrem]
    have e1 : balancedCapacity (r + 1) m = (u + 1) ^ (r + 1 - v) * (u + 2) ^ v := by
      simp only [balancedCapacity, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, u, v]
    have e2 : balancedCapacity r (r * u + (v - 1)) =
        (u + 1) ^ (r - (v - 1)) * (u + 2) ^ (v - 1) := by
      simp only [balancedCapacity, hrpos.ne', ↓reduceIte, hd, hm]
    have e1' : balancedCapacity (r + 1) m =
        (u + 1) ^ (r - (v - 1)) * ((u + 2) ^ (v - 1) * (u + 2)) := by
      rw [e1, show r + 1 - v = r - (v - 1) by omega, ← pow_succ, Nat.sub_add_cancel hvpos]
    rw [e1', e2, show u + 1 + 1 = u + 2 by omega]
    ac_rfl

theorem cappedCapacity_eq (cap r m : Nat) :
    cappedCapacity cap r m = min (balancedCapacity r m) cap := by
  induction r generalizing m with
  | zero => simp [cappedCapacity, balancedCapacity]
  | succ r ih =>
    simp only [cappedCapacity, ih, (balancedCapacity_step r m).2]
    generalize balancedCapacity r (m - batchSize (r + 1) m) = B
    generalize batchSize (r + 1) m = k
    by_cases h : B ≤ cap
    · rw [min_eq_left h]
    · rw [min_eq_right (Nat.le_of_not_ge h)]
      have h1 : cap ≤ (k + 1) * cap := Nat.le_mul_of_pos_left cap (Nat.succ_pos k)
      have h2 : cap ≤ (k + 1) * B := h1.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge h))
      rw [min_eq_right h1, min_eq_right h2]

private def remM : Nat → Nat → Nat → Nat
  | _, m, 0 => m
  | r, m, i + 1 => remM (r - 1) (m - batchSize r m) i

private def capAcc (cap acc r m : Nat) : Nat → Nat
  | 0 => acc
  | i + 1 =>
    let k := batchSize r m
    capAcc cap (min ((k + 1) * acc) cap) (r - 1) (m - k) i

private theorem remM_succ (r m i : Nat) :
    remM r m (i + 1) = remM r m i - batchSize (r - i) (remM r m i) := by
  induction i generalizing r m with
  | zero => simp [remM]
  | succ i ih =>
    simpa [remM, Nat.sub_sub, Nat.add_comm] using ih (r - 1) (m - batchSize r m)

private theorem remM_le (r m i : Nat) : remM r m i ≤ m := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [remM_succ]; exact (Nat.sub_le _ _).trans ih

private theorem capAcc_succ (cap acc r m i : Nat) :
    capAcc cap acc r m (i + 1) =
      min ((batchSize (r - i) (remM r m i) + 1) * capAcc cap acc r m i) cap := by
  induction i generalizing acc r m with
  | zero => simp [capAcc, remM]
  | succ i ih =>
    simpa [capAcc, remM, Nat.sub_sub, Nat.add_comm] using
      ih (min ((batchSize r m + 1) * acc) cap) (r - 1) (m - batchSize r m)

private theorem capAcc_le (cap acc r m i : Nat) (h : acc ≤ cap) :
    capAcc cap acc r m i ≤ cap := by
  cases i with
  | zero => exact h
  | succ i => rw [capAcc_succ]; exact min_le_right _ _

private theorem capAcc_final (cap acc r m : Nat) (h : acc ≤ cap) :
    capAcc cap acc r m r = min (balancedCapacity r m * acc) cap := by
  induction r generalizing m acc with
  | zero => simp [capAcc, balancedCapacity, min_eq_left h]
  | succ r ih =>
    simp only [capAcc, Nat.add_sub_cancel, ih _ _ (min_le_right _ _), (balancedCapacity_step r m).2]
    generalize balancedCapacity r (m - batchSize (r + 1) m) = B
    generalize batchSize (r + 1) m = k
    by_cases hle : (k + 1) * acc ≤ cap
    · rw [min_eq_left hle, ← Nat.mul_assoc, Nat.mul_comm B (k + 1)]
    · rw [min_eq_right (Nat.le_of_not_ge hle)]
      rcases Nat.eq_zero_or_pos B with rfl | hpos
      · simp
      · have h1 : cap ≤ B * cap := Nat.le_mul_of_pos_left cap hpos
        have h2 : cap ≤ (k + 1) * B * acc := by
          rw [Nat.mul_comm (k + 1) B, Nat.mul_assoc]
          exact h1.trans (Nat.mul_le_mul_left B (Nat.le_of_not_ge hle))
        rw [min_eq_right h1, min_eq_right h2]

section ClockHelpers

variable {A : Type} {s : A → List Bool} {n a b c d : A → Nat}

theorem Counts.cond {p : A → Bool} (hp : Tests s p) (ha : Counts s a) (hb : Counts s b) :
    Counts s (fun x => if p x then a x else b x) :=
  (Writes.branch hp ha hb).eq fun x => by cases hp' : p x <;> simp [hp']

theorem Counts.min (ha : Counts s a) (hb : Counts s b) : Counts s (fun x => min (a x) (b x)) :=
  (Counts.cond (ha.le hb) ha hb).same fun x => by
    simp only [decide_eq_true_eq]
    split <;> [rw [min_eq_left ‹_›]; rw [min_eq_right (by omega)]]

theorem frameWords_writer {k : A → Nat} (hk : Counts s k) (q : ∀ x, Fin (k x) → List Bool)
    (hq : Writes (rowInput s k) (fun z => q z.1 z.2)) :
    Writes s (fun x => RawSATBatch.frameWords (List.ofFn (q x))) := by
  have body := Writes.rows hk (fun x i => unary (q x i).length ++ q x i) (hq.length.unary.append hq)
  refine (hk.unary.append body).eq fun x => ?_
  simp only [RawSATBatch.frameWords, List.ofFn_eq_map, List.length_map, List.length_finRange,
    List.flatMap_map]

theorem lowBits_min (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x)))
    (fa : ∀ x, a x < 2 ^ n x) (fb : ∀ x, b x < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (min (a x) (b x))) :=
  (Writes.branch (lowBits_le ha hb fa fb) ha hb).eq fun x => by
    simp only [decide_eq_true_eq]
    split <;> [rw [min_eq_left ‹_›]; rw [min_eq_right (by omega)]]

private theorem shift_step (x k : Nat) :
    x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + if x.testBit k then 1 else 0 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

/-- MSB-first binary long division of an `n`-bit number `x` by a positive unary
divisor `d`. The quotient stays in `lowBits n` and the remainder is returned in unary. -/
theorem lowBits_divMod_counts (hn : Counts s n)
    (ha : Writes s (fun x => lowBits (n x) (a x))) (fa : ∀ x, a x < 2 ^ n x)
    (hd : Counts s d) (hpos : ∀ x, 0 < d x) :
    Writes s (fun x => lowBits (n x) (a x / d x)) ∧ Counts s (fun x => a x % d x) := by
  let pref (x : A) (i : Nat) := a x / 2 ^ (n x - i)
  let st (x : A) (i : Nat) := frame (lowBits (n x) (pref x i / d x)) (List.replicate (pref x i % d x) true)
  let cap (x : A) := 2 * n x + 1 + d x
  have hcap : Counts s cap := (((Counts.constant s 2).mul hn).add (Counts.constant s 1)).add hd
  have hstart : Writes s (fun x => st x 0) := by
    have p0 (x : A) : pref x 0 = 0 := by simp [pref, Nat.div_eq_of_lt (fa x)]
    refine ((zero_writer hn).pair (Counts.constant s 0)).eq fun x => ?_
    simp [st, p0]
  have hrun : Writes s (fun x => st x (n x)) := by
    refine Writes.boundedSteps hn hcap st hstart ?_ ?_
    · intro u src idx old
      obtain ⟨qOld, rOld⟩ := read_frame
        (w := fun z : Rows n => lowBits (n z.1) (pref z.1 z.2.val / d z.1))
        (r := fun z => List.replicate (pref z.1 z.2.val % d z.1) true) old
      have len := hn.pull Sigma.fst src
      have dv := hd.pull Sigma.fst src
      let k := fun z : Rows n => (⟨n z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩ : Fin (n z.1))
      have hk : Counts u (fun z => (k z).val) :=
        (len.sub (idx.add (Counts.constant u 1))).same fun _ => rfl
      have bit := low_digit (ha.pull Sigma.fst src) k hk
      have rOld : Counts u (fun z => pref z.1 z.2.val % d z.1) := rOld
      have cur := (rOld.add rOld).add (bit.weight (Counts.constant u 1))
      have ge := dv.le cur
      have q2 := sum_writer len qOld qOld
      have q21 := sum_writer len q2 (lowBits_of_counts len (Counts.constant u 1))
      have qNew := Writes.branch ge q21 q2
      have rNew := Counts.cond ge (cur.sub dv) cur
      refine (qNew.pair rNew).eq fun z => ?_
      have he : n z.1 - z.2.val = (k z).val + 1 := by have := z.2.isLt; simp only [k]; omega
      have hp : pref z.1 (z.2.val + 1) = 2 * pref z.1 z.2.val +
          if (a z.1).testBit (k z).val then 1 else 0 := by
        simpa only [pref, k, he] using shift_step (a z.1) (k z).val
      have hdm : d z.1 * (pref z.1 z.2.val / d z.1) + pref z.1 z.2.val % d z.1 =
          pref z.1 z.2.val := Nat.div_add_mod _ _
      have hrm : pref z.1 z.2.val % d z.1 < d z.1 := Nat.mod_lt _ (hpos z.1)
      have hdp : 0 < d z.1 := hpos z.1
      generalize hcv : pref z.1 z.2.val % d z.1 + pref z.1 z.2.val % d z.1 +
        (if (a z.1).testBit (k z).val then 1 else 0) = curVal
      simp only [st, decide_eq_true_eq]
      split
      · next hge =>
        have hdecomp : pref z.1 (z.2.val + 1) =
            d z.1 * (pref z.1 z.2.val / d z.1 + pref z.1 z.2.val / d z.1 + 1) +
            (curVal - d z.1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        have hlt : curVal - d z.1 < d z.1 := by split at hcv <;> omega
        simp only [hdecomp, Nat.mul_add_div hdp, Nat.div_eq_of_lt hlt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, hcv, hge, ↓reduceIte]
      · next hlt' =>
        have hdecomp : pref z.1 (z.2.val + 1) =
            d z.1 * (pref z.1 z.2.val / d z.1 + pref z.1 z.2.val / d z.1) + curVal := by
          rw [Nat.mul_add]
          omega
        have hlt : curVal < d z.1 := by omega
        simp only [hdecomp, Nat.mul_add_div hdp, Nat.div_eq_of_lt hlt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, hcv, hlt', ↓reduceIte]
    · intro x i _
      have hrm : pref x i % d x < d x := Nat.mod_lt _ (hpos x)
      simp only [st, cap, frame, List.length_append, unary_length, lowBits, List.length_ofFn,
        List.length_replicate]
      omega
  obtain ⟨hq, hr⟩ := read_frame
    (w := fun x => lowBits (n x) (pref x (n x) / d x))
    (r := fun x => List.replicate (pref x (n x) % d x) true) hrun
  exact ⟨hq.eq fun x => by simp [pref], (show Counts s (fun x => pref x (n x) % d x) from hr).same fun x => by simp [pref]⟩

/-- Convert an `n`-bit word to unary whenever a uniformly computable unary bound is known. -/
theorem counts_of_lowBits (hn : Counts s n)
    (ha : Writes s (fun x => lowBits (n x) (a x))) (fa : ∀ x, a x < 2 ^ n x)
    (hb : Counts s b) (hle : ∀ x, a x ≤ b x) : Counts s a := by
  let pref (x : A) (i : Nat) := a x / 2 ^ (n x - i)
  have hstart : Counts s (fun x => pref x 0) :=
    (Counts.constant s 0).same fun x => by simp [pref, Nat.div_eq_of_lt (fa x)]
  refine (show Counts s (fun x => pref x (n x)) from
    Writes.boundedSteps hn hb (fun x i => List.replicate (pref x i) true) hstart ?_ ?_).same
    fun x => by simp [pref]
  · intro u src idx old
    have len := hn.pull Sigma.fst src
    let k := fun z : Rows n => (⟨n z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩ : Fin (n z.1))
    have hk : Counts u (fun z => (k z).val) :=
      (len.sub (idx.add (Counts.constant u 1))).same fun _ => rfl
    have bit := low_digit (ha.pull Sigma.fst src) k hk
    have old : Counts u (fun z => pref z.1 z.2.val) := old
    refine ((old.add old).add (bit.weight (Counts.constant u 1))).same fun z => ?_
    have he : n z.1 - z.2.val = (k z).val + 1 := by have := z.2.isLt; simp only [k]; omega
    have hp := shift_step (a z.1) (k z).val
    simp only [pref, k, he] at hp ⊢
    omega
  · intro x i _
    simp only [List.length_replicate, pref]
    exact (Nat.div_le_self _ _).trans (hle x)

theorem batchSize_counts {r m : A → Nat} (hr : Counts s r) (hm : Counts s m) :
    Counts s (fun x => batchSize (r x) (m x)) := by
  have q := hm.div hr
  have extra := ((Counts.constant s 0).lt (hm.mod hr)).weight (Counts.constant s 1)
  exact (Counts.cond (hr.equal (Counts.constant s 0)) (Counts.constant s 0) (q.add extra)).same
    fun x => by simp only [batchSize, decide_eq_true_eq]

theorem splitOffset_writer {len k j : A → Nat} (hn : Counts s n)
    (hlen : Writes s (fun x => lowBits (n x) (len x))) (flen : ∀ x, len x < 2 ^ n x)
    (hk : Counts s k) (hj : Counts s j) :
    Writes s (fun x => lowBits (n x) (splitOffset (len x) (k x) (j x))) := by
  obtain ⟨q, rem⟩ := lowBits_divMod_counts hn hlen flen (hk.add (Counts.constant s 1))
    (fun _ => Nat.succ_pos _)
  have jq := product_writer hn (lowBits_of_counts hn hj) q
  have mjr := lowBits_of_counts hn (Counts.min hj rem)
  exact (sum_writer hn jq mjr).eq fun _ => rfl

theorem chunkLen_writer {len k j : A → Nat} (hn : Counts s n)
    (hlen : Writes s (fun x => lowBits (n x) (len x))) (flen : ∀ x, len x < 2 ^ n x)
    (hk : Counts s k) (hj : Counts s j) (hjk : ∀ x, j x ≤ k x) :
    Writes s (fun x => lowBits (n x) (chunkLen (len x) (k x) (j x))) := by
  have off0 := splitOffset_writer hn hlen flen hk hj
  have off1 := splitOffset_writer hn hlen flen hk (hj.add (Counts.constant s 1))
  have off_le (x : A) (t : Nat) (ht : t ≤ k x + 1) : splitOffset (len x) (k x) t ≤ len x := by
    have hdm : (k x + 1) * (len x / (k x + 1)) + len x % (k x + 1) = len x :=
      Nat.div_add_mod _ _
    have hmul : t * (len x / (k x + 1)) ≤ (k x + 1) * (len x / (k x + 1)) :=
      Nat.mul_le_mul_right _ ht
    have hmin : Nat.min t (len x % (k x + 1)) ≤ len x % (k x + 1) := Nat.min_le_right _ _
    unfold splitOffset
    omega
  exact WitnessBreakpoint.sub_bits hn off1 off0
    (fun x => (off_le x (j x + 1) (by have := hjk x; omega)).trans_lt (flen x))
    (fun x => (off_le x (j x) (by have := hjk x; omega)).trans_lt (flen x))

theorem activeCount_counts {len k : A → Nat} (hn : Counts s n)
    (hlen : Writes s (fun x => lowBits (n x) (len x))) (flen : ∀ x, len x < 2 ^ n x)
    (hk : Counts s k) : Counts s (fun x => activeCount (len x) (k x)) := by
  let w (x : A) := n x + k x + 1
  have hw : Counts s w := (hn.add hk).add (Counts.constant s 1)
  have flenw (x : A) : len x < 2 ^ w x :=
    (flen x).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have fkw (x : A) : k x < 2 ^ w x :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have lenw := lowBits_resize hw hlen flen
  have kw := lowBits_of_counts hw hk
  have pos := lowBits_lt (zero_writer hw) lenw (fun _ => Nat.two_pow_pos _) flenw
  have lm1 := WitnessBreakpoint.sub_bits hw lenw (lowBits_of_counts hw (Counts.constant s 1))
    flenw (fun _ => Nat.one_lt_two_pow (by dsimp [w]; omega))
  have clamped := lowBits_min lm1 kw
    (fun x => (Nat.sub_le _ _).trans_lt (flenw x)) fkw
  have asCnt := counts_of_lowBits hw clamped
    (fun x => (min_le_right _ _).trans_lt (fkw x)) hk (fun x => min_le_right _ _)
  exact (Counts.cond pos asCnt (Counts.constant s 0)).same fun x => by
    simp only [activeCount, decide_eq_true_eq, min_comm]

/-- Compute `cappedCapacity cap r m = min (balancedCapacity r m) cap` in `lowBits n`
using `r` unary rounds without ever overflowing or materializing `balancedCapacity r m`. -/
theorem cappedCapacity_writer {cap r m : A → Nat} (hn : Counts s n)
    (hcap : Writes s (fun x => lowBits (n x) (cap x))) (fcap : ∀ x, cap x < 2 ^ n x)
    (hr : Counts s r) (hm : Counts s m) :
    Writes s (fun x => lowBits (n x) (cappedCapacity (cap x) (r x) (m x))) := by
  let a0 (x : A) := min 1 (cap x)
  let st (x : A) (i : Nat) :=
    frame (lowBits (n x) (capAcc (cap x) (a0 x) (r x) (m x) i))
      (List.replicate (remM (r x) (m x) i) true)
  let bound (x : A) := 2 * n x + 1 + m x
  have hbound : Counts s bound := (((Counts.constant s 2).mul hn).add (Counts.constant s 1)).add hm
  have hstart : Writes s (fun x => st x 0) := by
    let n1 (x : A) := n x + 1
    have hn1 : Counts s n1 := hn.add (Counts.constant s 1)
    have w1 := lowBits_of_counts hn1 (Counts.constant s 1)
    have wc := lowBits_resize hn1 hcap fcap
    have f1 (x : A) : 1 < 2 ^ n1 x := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
    have fc1 (x : A) : cap x < 2 ^ n1 x :=
      (fcap x).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have ha0 := lowBits_resize hn (lowBits_min w1 wc f1 fc1)
      (fun x => (min_le_right 1 (cap x)).trans_lt (fc1 x))
    exact (ha0.pair hm).eq fun x => by simp [st, capAcc, remM, a0]
  have hrun : Writes s (fun x => st x (r x)) := by
    refine Writes.boundedSteps hr hbound st hstart ?_ ?_
    · intro u src idx old
      obtain ⟨accW, mW⟩ := read_frame
        (w := fun z : Rows r => lowBits (n z.1) (capAcc (cap z.1) (a0 z.1) (r z.1) (m z.1) z.2.val))
        (r := fun z => List.replicate (remM (r z.1) (m z.1) z.2.val) true) old
      have len := hn.pull Sigma.fst src
      have rLeft := (hr.pull Sigma.fst src).sub idx
      have kW := batchSize_counts rLeft mW
      let big (z : Rows r) := n z.1 + (m z.1 + 1)
      have hbig : Counts u big := len.add ((hm.pull Sigma.fst src).add (Counts.constant u 1))
      have facc (z : Rows r) : capAcc (cap z.1) (a0 z.1) (r z.1) (m z.1) z.2.val < 2 ^ n z.1 :=
        (capAcc_le _ _ _ _ _ (min_le_right _ _)).trans_lt (fcap z.1)
      have accB := lowBits_resize hbig accW facc
      have k1B := lowBits_of_counts hbig (kW.add (Counts.constant u 1))
      have prodB := product_writer hbig k1B accB
      have capB := lowBits_resize hbig (hcap.pull Sigma.fst src) (fun z => fcap z.1)
      have hk_le (z : Rows r) : batchSize (r z.1 - z.2.val) (remM (r z.1) (m z.1) z.2.val) ≤ m z.1 := by
        have hpos : 0 < r z.1 - z.2.val := by have := z.2.isLt; omega
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hr']
        exact (balancedCapacity_step r' _).1.trans (remM_le _ _ _)
      have fprod (z : Rows r) :
          (batchSize (r z.1 - z.2.val) (remM (r z.1) (m z.1) z.2.val) + 1) *
            capAcc (cap z.1) (a0 z.1) (r z.1) (m z.1) z.2.val < 2 ^ big z := by
        have h1 : batchSize (r z.1 - z.2.val) (remM (r z.1) (m z.1) z.2.val) + 1 < 2 ^ (m z.1 + 1) :=
          (Nat.add_le_add_right (hk_le z) 1).trans_lt Nat.lt_two_pow_self
        have h2 := facc z
        dsimp [big]
        rw [Nat.pow_add, Nat.mul_comm (2 ^ n z.1)]
        exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
      have fcapB (z : Rows r) : cap z.1 < 2 ^ big z :=
        (fcap z.1).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [big]; omega))
      have minB := lowBits_min prodB capB fprod fcapB
      have accNew := lowBits_resize len minB (fun z => (min_le_right _ _).trans_lt (fcapB z))
      have mW : Counts u (fun z => remM (r z.1) (m z.1) z.2.val) := mW
      have mNew := mW.sub kW
      refine (accNew.pair mNew).eq fun z => ?_
      simp only [st, capAcc_succ, remM_succ]
    · intro x i _
      have := remM_le (r x) (m x) i
      simp only [st, bound, frame, List.length_append, unary_length, lowBits, List.length_ofFn,
        List.length_replicate]
      omega
  have out := (read_frame
    (w := fun x => lowBits (n x) (capAcc (cap x) (a0 x) (r x) (m x) (r x)))
    (r := fun x => List.replicate (remM (r x) (m x) (r x)) true) hrun).1
  refine out.eq fun x => ?_
  rw [capAcc_final _ _ _ _ (min_le_right _ _), cappedCapacity_eq]
  cases hc : cap x with
  | zero => simp
  | succ c => simp

end ClockHelpers

end NPOracle.MultiRoundSim
