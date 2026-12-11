import Theoretical.Witness.Q2SimulatorModel
import Theoretical.Witness.MultiRoundSim
import Theoretical.Witness.RankCutPlan
import Theoretical.Rank.RankProgramNP
import Theoretical.Rank.RankQueries

namespace NPOracle.Q2Simulator

open BitEmit BitOracleTime MultiRoundSim ProjectionBucket RandomCutSampling
  RankTruncation SATQueryCertificate TodaExistential.Timed Polynomial

section

variable {A : Type} {s : A → List Bool} {D : A → Program} {a r m t : A → Nat}

/-- The Q2 protocol is uniformly clocked: it computes the capped capacity,
draws the rotation via bounded rejection sampling, indexes breakpoints in
binary, and emits unary threshold queries for the balanced batches. -/
theorem protocol_clocked (M : Uniform s D) (ha : Counts s a) (hr : Counts s r)
    (hm : Counts s m) (ht : Counts s t) :
    (protocol s D a r m t).Clocked (encodeInput s) := by
  let enc := encodeInput s (a := a) (r := r) (m := m) (t := t)
  obtain ⟨hsrc, hcoins⟩ := read_frame
    (w := fun z : Input a r m t => s z.1)
    (r := fun z => List.ofFn z.2) (Writes.input enc)
  have ha' := ha.pull Sigma.fst hsrc
  have hr' := hr.pull Sigma.fst hsrc
  have hm' := hm.pull Sigma.fst hsrc
  have ht' := ht.pull Sigma.fst hsrc
  let n (z : Input a r m t) := a z.1 + 3
  have hn : Counts enc n := ha'.add (Counts.constant enc 3)
  have fit (z : Input a r m t) : 2 * ((rotation z).a + 1) < 2 ^ n z := by
    change 2 * (a z.1 + 1) < 2 ^ (a z.1 + 3)
    have h1 : a z.1 + 1 ≤ 2 ^ a z.1 := Nat.lt_two_pow_self
    rw [show 2 ^ (a z.1 + 3) = 8 * 2 ^ a z.1 by rw [Nat.pow_add]; ring]
    omega
  have haW : Writes enc (fun z => lowBits (n z) (a z.1)) := lowBits_of_counts hn ha'
  have fa1 (z : Input a r m t) : a z.1 + 1 < 2 ^ n z := by
    have := fit z; change 2 * (a z.1 + 1) < _ at this; omega
  have a1W := sum_writer hn haW (lowBits_of_counts hn (Counts.constant enc 1))
  have capW := cappedCapacity_writer hn a1W fa1 hr' hm'
  have fcap (z : Input a r m t) : cappedCapacity (a z.1 + 1) (r z.1) (m z.1) < 2 ^ n z := by
    rw [cappedCapacity_eq]; exact (min_le_right _ _).trans_lt (fa1 z)
  have kW : Writes enc (fun z => lowBits (n z) (budgetK (a z.1) (r z.1) (m z.1))) :=
    (WitnessBreakpoint.sub_bits hn capW (lowBits_of_counts hn (Counts.constant enc 1))
      fcap (fun z => by have := fa1 z; omega)).eq fun z => by rw [budgetK, rotK_eq_capped]
  have kC : Counts enc (fun z => budgetK (a z.1) (r z.1) (m z.1)) :=
    counts_of_lowBits hn kW (fun z => (rotK_le _ _ _).trans_lt (by have := fa1 z; omega))
      ha' (fun z => rotK_le _ _ _)
  have diffC := ha'.sub kC
  have evenT := (diffC.mod (Counts.constant enc 2)).equal (Counts.constant enc 0)
  have zeroT := ha'.equal (Counts.constant enc 0)
  have perC : Counts enc (fun z => rotPeriod (a z.1) (budgetK (a z.1) (r z.1) (m z.1))) :=
    (Counts.cond zeroT (Counts.constant enc 1)
      (Counts.cond evenT ha' (ha'.add (Counts.constant enc 1)))).same fun z => by
        simp only [rotPeriod, decide_eq_true_eq]
  have hb : Counts enc (fun z => blockBits (a z.1) (r z.1) (m z.1)) := perC.clog
  obtain ⟨hrotM, hrotU, hrotD⟩ := sampleRotation_writer hn haW hr' hm' hb ht'
    fit (fun z => Nat.le_pow_clog (by decide) _) (fun z => z.2) hcoins
  let U := { p : Input a r m t × Nat // 1 ≤ p.2 ∧ p.2 ≤ (rotation p.1).a }
  have hq : Writes (fun u : U => frame (enc u.val.1) (lowBits (n u.val.1) u.val.2))
      (fun u => ThresholdEncoding.unary u.val.2 ++ s u.val.1.1) := by
    obtain ⟨hz, hkW⟩ := read_frame
      (w := fun u : U => enc u.val.1)
      (r := fun u => lowBits (n u.val.1) u.val.2) (Writes.input _)
    have hnU := hn.pull (fun u : U => u.val.1) hz
    have haU := ha'.pull (fun u : U => u.val.1) hz
    have hkC := counts_of_lowBits hnU hkW
      (fun u => u.property.2.trans_lt (Nat.lt_of_succ_lt (fa1 u.val.1)))
      haU (fun u => u.property.2)
    have hsU := hsrc.pull (fun u : U => u.val.1) hz
    exact hkC.unary.append hsU
  have hoff : Tests enc (fun z => (D z.1).bottom) :=
    M.bottom (fun z : Input a r m t => z.1) hsrc
  exact breakpointProtocol_clocked (fun z => r z.1) (fun z => m z.1) rotation
    (fun z k => ThresholdEncoding.unary k ++ s z.1) (fun z => (D z.1).bottom)
    hn hr' hm' haW hrotM hrotU hrotD fit hq hoff

private theorem reaches_iff {d : Program} {v k : Nat}
    (hr : IsRank d.graph d.output d.system v) : d.reaches k ↔ k ≤ v := by
  refine ⟨hr.2 k, fun hk => ?_⟩
  obtain ⟨_, _, levels⟩ := rank_levels hr
  exact rank_monotone (levels ⟨k, Nat.lt_succ_of_le hk⟩).2.1
    (levels ⟨k, Nat.lt_succ_of_le hk⟩).2.2.1

theorem protocol_eval {O : List Bool → Prop}
    (hO : ∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k)
    {x : A} {v : Nat}
    (hr : IsRank (D x).graph (D x).output (D x).system v) (hv : v ≤ a x)
    (coins : Transcript (coinWidth (a x) (r x) (m x) (t x))) :
    (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ =
      Bool.xor (D x).bottom ((rotation (a := a) (r := r) (m := m) (t := t) ⟨x, coins⟩).prediction v) := by
  have hcap : (rotation (a := a) (r := r) (m := m) (t := t) ⟨x, coins⟩).count + 1 ≤
      balancedCapacity (r x) (m x) := by
    have hc : (rotation (a := a) (r := r) (m := m) (t := t) ⟨x, coins⟩).count ≤
        budgetK (a x) (r x) (m x) := by
      unfold rotation sampleRotation
      exact rotAt_count_le _ _ _ _
    have hp := balancedCapacity_pos (r x) (m x)
    have hm' : budgetK (a x) (r x) (m x) ≤ balancedCapacity (r x) (m x) - 1 := min_le_right _ _
    omega
  exact breakpointProtocol_eval (fun z => r z.1) (fun z => m z.1)
    (rotation (a := a) (r := r) (m := m) (t := t))
    (fun z k => ThresholdEncoding.unary k ++ s z.1) (fun z => (D z.1).bottom)
    (characteristic O) ⟨x, coins⟩ hv hcap (fun k _ _ => by
      unfold characteristic
      exact decide_eq_decide.mpr ((hO x k).trans (reaches_iff hr)))

theorem protocol_success {O : List Bool → Prop}
    (hO : ∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k)
    (valid : ∀ x, (D x).Valid) {x : A} {v : Nat}
    (hr : IsRank (D x).graph (D x).output (D x).system v) (hv : v ≤ a x) :
    |prob (fun coins : Transcript (coinWidth (a x) (r x) (m x) (t x)) =>
        (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ = (D x).answer) -
        optimalSuccess (a x) (budgetK (a x) (r x) (m x))| ≤ (1 / 2 : ℝ) ^ (t x) := by
  have hans : (D x).answer = Bool.xor (D x).bottom (v % 2 == 1) := rank_output (valid x) hr
  have heq : (fun coins : Transcript (coinWidth (a x) (r x) (m x) (t x)) =>
        (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ = (D x).answer) =
      (fun coins =>
        Bool.xor (D x).bottom ((sampleRotation (a x) (budgetK (a x) (r x) (m x))
          (blockBits (a x) (r x) (m x)) (t x) (min_le_left _ _)
          (Nat.le_pow_clog (by decide) _) coins).prediction v) =
          Bool.xor (D x).bottom (v % 2 == 1)) := by
    funext coins
    rw [protocol_eval hO hr hv coins, hans]
    rfl
  rw [heq]
  exact sampleRotation_prob_half _ _ _ _ v (min_le_left _ _)
    (rotBits_fit _ _).1 (rotBits_fit _ _).2 (D x).bottom

/-- End-to-end §9 (Q2) simulator: wires fair-bit bounded rejection sampling,
rotation breakpoint indexing, and balanced batch scheduling into a single
polynomial-time `BitOracleTime.Machine` querying one uniform NP language `O`.
The machine runs in time polynomial in `(s x).length`, issues `r x` non-adaptive
batches of at most `m x` total queries in exact trace order, and achieves
`p*(a x, K)` within `(1 / 2) ^ (t x)` on every rank-bounded instance. -/
theorem simulator_machine (M : Uniform s D) (valid : ∀ x, (D x).Valid)
    (ha : Counts s a) (hr : Counts s r) (hm : Counts s m) (ht : Counts s t) :
    ∃ (O : List Bool → Prop) (TM : Machine) (clock : Polynomial Nat),
      InNP O ∧
      (∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k) ∧
      (protocol s D a r m t).Simulates TM clock (encodeInput s) ∧
      (∀ x coins,
        ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).length = r x ∧
        (protocol s D a r m t).totalQueries (characteristic O) ⟨x, coins⟩ ≤ m x ∧
        ∀ w ∈ ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).flatten,
          ∃ k, 1 ≤ k ∧ k ≤ a x ∧ w = ThresholdEncoding.unary k ++ s x) ∧
      (∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        |prob (fun coins : Transcript (coinWidth (a x) (r x) (m x) (t x)) =>
            (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ = (D x).answer) -
            optimalSuccess (a x) (budgetK (a x) (r x) (m x))| ≤ (1 / 2 : ℝ) ^ (t x)) := by
  obtain ⟨O, np, hO⟩ := RankCutPlan.thresholds M valid
  obtain ⟨TM, clock, hsim⟩ := compile_machine (protocol_clocked M ha hr hm ht)
  refine ⟨O, TM, clock, np, hO, hsim, fun x coins => ⟨?_, ?_, ?_⟩,
    fun x v hr' hv => protocol_success hO valid hr' hv⟩
  · exact breakpointProtocol_batches_length ..
  · exact breakpointProtocol_query_budget ..
  · intro w hw
    obtain ⟨j, _, rfl, h1, h2⟩ := breakpointProtocol_queries_mem _ _ _ _ _ _ _ hw
    exact ⟨_, h1, h2, rfl⟩

/-- Corollary bounding total steps directly by a polynomial in the unframed
instance length `(s x).length` (independent of the coin tape). -/
theorem simulator_machine_instance_clock (M : Uniform s D) (valid : ∀ x, (D x).Valid)
    (ha : Counts s a) (hr : Counts s r) (hm : Counts s m) (ht : Counts s t) :
    ∃ (O : List Bool → Prop) (TM : Machine) (clock : Polynomial Nat),
      InNP O ∧
      (∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k) ∧
      (∀ x coins, ∃ c,
        TraceWithin (TM.step (characteristic O)) TM.queryAt
          (Turing.initList TM.base ((encodeInput s ⟨x, coins⟩).map TM.inputAlphabet.symm)) c
          (clock.eval (s x).length)
          ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).flatten ∧
        c.l = none ∧
        (c.stk TM.base.k₁).map TM.outputAlphabet =
          [(protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩]) ∧
      (∀ x coins,
        ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).length = r x ∧
        (protocol s D a r m t).totalQueries (characteristic O) ⟨x, coins⟩ ≤ m x) ∧
      (∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        optimalSuccess (a x) (budgetK (a x) (r x) (m x)) - (1 / 2 : ℝ) ^ (t x) ≤
          prob (fun coins : Transcript (coinWidth (a x) (r x) (m x) (t x)) =>
            (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ = (D x).answer)) := by
  obtain ⟨O, TM, rawClock, np, hO, hsim, hbud, hprob⟩ := simulator_machine M valid ha hr hm ht
  obtain ⟨pa, hpa⟩ := ha.bound
  obtain ⟨pt, hpt⟩ := ht.bound
  let lenPoly : Polynomial Nat := C 2 * X + C 1 + pt * (pa + C 1)
  let clock : Polynomial Nat := rawClock.comp lenPoly
  obtain ⟨out, trace, htr, hspec⟩ := hsim (characteristic O)
  refine ⟨O, TM, clock, np, hO, fun x coins => ?_,
    fun x coins => ⟨(hbud x coins).1, (hbud x coins).2.1⟩,
    fun x v hr' hv => by have := (abs_sub_le_iff.mp (hprob x v hr' hv)).2; linarith⟩
  obtain ⟨c, hran, halt, hout⟩ := htr (encodeInput s ⟨x, coins⟩)
  obtain ⟨hteq, hoeq⟩ := hspec ⟨x, coins⟩
  have hbits_le : blockBits (a x) (r x) (m x) ≤ a x + 1 := by
    unfold blockBits rotBits
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hper : rotPeriod (a x) (budgetK (a x) (r x) (m x)) ≤ a x + 1 := by
      unfold rotPeriod; split <;> [omega; split <;> omega]
    exact hper.trans Nat.lt_two_pow_self.le
  have hlen : (encodeInput s ⟨x, coins⟩).length ≤ lenPoly.eval (s x).length := by
    simp only [encodeInput, RawSATBatch.beforeInput, frame, List.length_append,
      ThresholdEncoding.unary_length, List.length_ofFn, coinWidth, lenPoly,
      eval_add, eval_mul, eval_C, eval_X]
    have hmul : t x * blockBits (a x) (r x) (m x) ≤ pt.eval (s x).length * (pa.eval (s x).length + 1) :=
      Nat.mul_le_mul (hpt x) (hbits_le.trans (Nat.add_le_add_right (hpa x) 1))
    omega
  rw [hteq] at hran
  rw [hoeq] at hout
  refine ⟨c, hran.widen ?_, halt, hout⟩
  rw [eval_comp]
  exact RawSATBatch.nat_polynomial_eval_monotone rawClock hlen

end

end NPOracle.Q2Simulator
