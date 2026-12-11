import Theoretical.Witness.Q3SimulatorModel
import Theoretical.Witness.MultiRoundSim
import Theoretical.Witness.WitnessBreakpoint
import Paper.NegativeSharp

namespace NPOracle.Q3Simulator

open BitEmit BitOracleTime MultiRoundSim ProjectionBucket RandomCutSampling
  WitnessBreakpoint SATQueryCertificate TodaExistential.Timed ThresholdEncoding

private theorem unary_append_inj {a b : Nat} {u v : List Bool}
    (h : unary a ++ u = unary b ++ v) : a = b ∧ u = v := by
  have ha := congrArg (BitEmit.indexOnes.apply false) h
  rw [BitEmit.first_ones, BitEmit.first_ones] at ha
  have hab : a = b := by
    have := congrArg List.length ha; simpa using this
  subst hab
  exact ⟨rfl, List.append_cancel_left h⟩

theorem thresholdLanguage_iff_truth (O : OracleDiagonal.Oracle) {q : Nat} (w : Nat)
    (cut : Transcript q) :
    thresholdLanguage O (encodeQuery w cut) ↔ (query q w (binaryValue cut)).truth O := by
  constructor
  · rintro ⟨q', w', cut', br, heq, hall, hok⟩
    simp only [encodeQuery, List.append_assoc] at heq
    obtain ⟨hq, rest⟩ := unary_append_inj heq
    subst hq
    obtain ⟨hw, hcut⟩ := unary_append_inj rest
    subst hw
    have hc : cut = cut' := List.ofFn_injective hcut
    subst hc
    exact ⟨br, hall, hok⟩
  · rintro ⟨br, hall, hok⟩
    exact ⟨q, w, cut, br, rfl, hall, hok⟩

theorem thresholdLanguage_iff_le (O : OracleDiagonal.Oracle) {q : Nat} (w : Nat)
    (cut : Transcript q) :
    thresholdLanguage O (encodeQuery w cut) ↔
      binaryValue cut ≤ binaryValue (run (system O q w)) :=
  (thresholdLanguage_iff_truth O w cut).trans (WitnessBreakpoint.truth O q w (binaryValue cut))

theorem thresholdLanguage_iff_certificate (O : OracleDiagonal.Oracle) {q : Nat} (w : Nat)
    (cut : Transcript q) :
    thresholdLanguage O (encodeQuery w cut) ↔
      ∃ (x : Transcript q) (z : Transcript (q * w)),
        accepts (binaryValue cut) x (fun i => O (request x z i)) :=
  (thresholdLanguage_iff_le O w cut).trans (WitnessBreakpoint.certificate O q w (binaryValue cut))

theorem lastBit_eq_parity (q : Nat) (v : Transcript q) :
    lastBit q v = (binaryValue v % 2 == 1) := by
  cases q with
  | zero => simp [lastBit, binaryValue]
  | succ q =>
    have h1 : lastBit (q + 1) v = v (Fin.last q) := by simp [lastBit, Fin.last]
    have h2 : v (Fin.last q) = binaryTranscript (q + 1) (binaryValue v) (Fin.last q) := by
      rw [encode_binaryValue]
    rw [h1, h2, binaryTranscript_last]
    exact Bool.eq_iff_iff.mpr (by simp)

theorem completeNegative_lastBit_rank (q : Nat) :
    IsRank (CompleteNegative q) (lastBit q) (topSystem q) (maxRank q) := by
  have h := complete_negative_change_count q (lastBit q)
  have hcongr : prefixChanges (fun k => lastBit q (binaryTranscript q k)) (2 ^ q - 1) =
      prefixChanges (fun j => decide (j % 2 = 1)) (2 ^ q - 1) := by
    apply prefixChanges_congr
    intro i hi
    have hlt : i < 2 ^ q := by have hp : 0 < 2 ^ q := Nat.two_pow_pos q; omega
    rw [lastBit_eq_parity, binaryValue_encode, Nat.mod_eq_of_lt hlt]
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [hcongr, prefixChanges_parity] at h
  exact h

theorem encodeInput_length (z : Input) :
    (encodeInput z).length = z.q + z.w + z.r + z.m + z.t + 5 + z.t * z.q := by
  simp only [encodeInput, List.length_append, unary_length, List.length_ofFn]
  omega

private theorem parseVerifier {X : Type} {t : X → List Bool} (u : X → VerifierInput)
    (hu : Writes t (fun x => encodeVerifierInput (u x))) :
    Counts t (fun x => (u x).q) ∧ Counts t (fun x => (u x).w) ∧
    Writes t (fun x => List.ofFn (u x).cut) ∧
    Writes t (fun x => List.ofFn (u x).x) ∧
    Writes t (fun x => List.ofFn (u x).z) := by
  obtain ⟨qW, witW⟩ := read_frame
    (w := fun x => encodeQuery (u x).w (u x).cut)
    (r := fun x => List.ofFn (u x).x ++ List.ofFn (u x).z) hu
  have qW' : Writes t (fun x => unary (u x).q ++ (unary (u x).w ++ List.ofFn (u x).cut)) :=
    qW.eq fun x => by simp [encodeQuery, List.append_assoc]
  obtain ⟨hq, r1⟩ := Writes.splitUnary qW'
  obtain ⟨hw, hcut⟩ := Writes.splitUnary r1
  have hx : Writes t (fun x => List.ofFn (u x).x) :=
    (witW.take hq).eq fun x => by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hz : Writes t (fun x => List.ofFn (u x).z) :=
    (witW.drop hq).eq fun x => by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
  exact ⟨hq, hw, hcut, hx, hz⟩

/-- The one-round base-oracle verifier for `thresholdLanguage` is uniformly
clocked, directly combining `WitnessBreakpoint.requests` and `WitnessBreakpoint.verifier`. -/
theorem verifierProtocol_clocked : verifierProtocol.Clocked encodeVerifierInput := by
  let enc (_ : VerifierInput) (st : List Bool) := st
  let cap (v : VerifierInput) := v.q
  refine ⟨enc, cap, Counts.constant encodeVerifierInput 1,
    (parseVerifier id (Writes.input encodeVerifierInput)).1,
    Writes.fixed encodeVerifierInput [], ?_, ?_, ?_, ?_⟩
  · intro O v i hi
    cases i with
    | zero => simp [enc, cap, Protocol.run, verifierProtocol]
    | succ i =>
      cases i with
      | zero => simp [enc, cap, Protocol.run, verifierProtocol]
      | succ i => simp [verifierProtocol] at hi
  · let t : verifierProtocol.RoundDomain → List Bool :=
      fun z => frame (encodeVerifierInput z.val.1) (enc z.val.1 z.val.2.2)
    obtain ⟨hv, _⟩ := read_frame (s := t)
      (w := fun z => encodeVerifierInput z.val.1)
      (r := fun z => enc z.val.1 z.val.2.2) (Writes.input t)
    obtain ⟨hq, hw, _, hx, hz⟩ := parseVerifier (t := t) (fun z => z.val.1) hv
    exact frameWords_writer (s := t) (k := fun z => z.val.1.q) hq
      (fun z i => request z.val.1.x z.val.1.z i)
      (WitnessBreakpoint.requests (s := t) (m := fun z => z.val.1.q) (n := fun z => z.val.1.w)
        hq hw (fun z => z.val.1.x) (fun z => z.val.1.z) hx hz)
  · let t : verifierProtocol.StepDomain → List Bool :=
      fun z => frame (frame (encodeVerifierInput z.val.1) (enc z.val.1 z.val.2.2.1)) z.val.2.2.2
    exact (read_frame (s := t)
      (w := fun z => frame (encodeVerifierInput z.val.1) (enc z.val.1 z.val.2.2.1))
      (r := fun z => z.val.2.2.2) (Writes.input t)).2
  · let t : verifierProtocol.FinalDomain → List Bool :=
      fun z => frame (encodeVerifierInput z.val.1) (enc z.val.1 z.val.2)
    obtain ⟨hv, hrep⟩ := read_frame (s := t)
      (w := fun z => encodeVerifierInput z.val.1)
      (r := fun z => enc z.val.1 z.val.2) (Writes.input t)
    obtain ⟨hq, _, hcut, hx, _⟩ := parseVerifier (t := t) (fun z => z.val.1) hv
    have hans : Writes t (fun z => List.ofFn fun i : Fin z.val.1.q => z.val.2.getD i.val false) := by
      refine hrep.eq fun z => ?_
      obtain ⟨O, hO⟩ := z.property
      rw [hO]
      apply List.ext_getElem
      · simp [enc, Protocol.run, verifierProtocol]
      · intro i hi _
        simp [enc, Protocol.run, verifierProtocol]
    have hchk := WitnessBreakpoint.verifier (s := t) (m := fun z => z.val.1.q)
      hq (fun z => z.val.1.cut) (fun z => z.val.1.x)
      (fun z i => z.val.2.getD i.val false) hcut hx hans
    exact hchk.same fun z => Bool.eq_iff_iff.mpr (by simp [verifierProtocol, accepts])

/-- The Q3 multi-round simulator is uniformly clocked in `encodeInput`. -/
theorem protocol_clocked : protocol.Clocked encodeInput := by
  have inEq : Writes encodeInput (fun z => unary z.q ++
      (unary z.w ++ (unary z.r ++ (unary z.m ++ (unary z.t ++ List.ofFn z.coins))))) :=
    (Writes.input encodeInput).eq fun z => by simp [encodeInput, List.append_assoc]
  obtain ⟨hq, r1⟩ := Writes.splitUnary inEq
  obtain ⟨hw, r2⟩ := Writes.splitUnary r1
  obtain ⟨hr, r3⟩ := Writes.splitUnary r2
  obtain ⟨hm, r4⟩ := Writes.splitUnary r3
  obtain ⟨ht, hcoins⟩ := Writes.splitUnary r4
  let n (z : Input) := z.q + 2
  have hn : Counts encodeInput n := hq.add (Counts.constant _ 2)
  have fit (z : Input) : 2 * ((rotation z).a + 1) < 2 ^ n z := by
    change 2 * (2 ^ z.q - 1 + 1) < 2 ^ (z.q + 2)
    have hp : 1 ≤ 2 ^ z.q := Nat.one_le_two_pow
    rw [show 2 ^ (z.q + 2) = 4 * 2 ^ z.q by rw [Nat.pow_add]; ring]
    omega
  have powqW := two_pow_writer hn hq
  have haW : Writes encodeInput (fun z => lowBits (n z) (maxRank z.q)) :=
    sub_bits hn powqW (lowBits_of_counts hn (Counts.constant _ 1))
      (fun z => Nat.pow_lt_pow_right (by decide) (by dsimp [n]; omega))
      (fun z => Nat.one_lt_two_pow (by dsimp [n]; omega))
  have hper_le (z : Input) : rotPeriod (maxRank z.q) (budgetK z.q z.r z.m) ≤ 2 ^ z.q := by
    have hp : 1 ≤ 2 ^ z.q := Nat.one_le_two_pow
    unfold rotPeriod maxRank; split <;> [omega; split <;> omega]
  obtain ⟨hrotM, hrotU, hrotD⟩ := sampleRotation_writer hn haW hr hm hq ht
    fit hper_le (fun z => z.coins) hcoins
  let U := { p : Input × Nat // 1 ≤ p.2 ∧ p.2 ≤ (rotation p.1).a }
  have hqW : Writes (fun u : U => frame (encodeInput u.val.1) (lowBits (n u.val.1) u.val.2))
      (fun u => encodeQuery u.val.1.w (binaryTranscript u.val.1.q u.val.2)) := by
    obtain ⟨hz, hkW⟩ := read_frame
      (w := fun u : U => encodeInput u.val.1)
      (r := fun u => lowBits (n u.val.1) u.val.2) (Writes.input _)
    have hqU := hq.pull (fun u : U => u.val.1) hz
    have hwU := hw.pull (fun u : U => u.val.1) hz
    have hcutLow := lowBits_resize hqU hkW (fun u => by
      have := u.property.2; have := fit u.val.1; omega)
    have hcut : Writes _ (fun u : U => List.ofFn (binaryTranscript u.val.1.q u.val.2)) :=
      (hcutLow.map BitEmit.reverse).eq fun u => by
        rw [← NegativeSharp.bits, List.reverse_reverse]
    exact (hqU.unary.append hwU.unary).append hcut
  exact breakpointProtocol_clocked (fun z => z.r) (fun z => z.m) rotation
    (fun z k => encodeQuery z.w (binaryTranscript z.q k)) (fun _ => false)
    hn hr hm haW hrotM hrotU hrotD fit hqW (Tests.fixed _ false)

/-- Exact rejection-remainder count `2^q - period`: `0` when `q = 0` or `a - K`
is odd, and `1` when `q ≥ 1` and `a - K` is even. -/
theorem rejection_count (q r m : Nat) :
    let a := maxRank q
    let K := budgetK q r m
    let rem := 2 ^ q - rotPeriod a K
    (rem = if q = 0 ∨ (a - K) % 2 ≠ 0 then 0 else 1) ∧ 2 * rem ≤ 2 ^ q := by
  dsimp only
  cases q with
  | zero =>
    have : budgetK 0 r m = 0 := by simp [budgetK, rotK, maxRank]
    simp [maxRank, this, rotPeriod]
  | succ q =>
    have hp : 2 ≤ 2 ^ (q + 1) := by
      have := Nat.one_le_two_pow (n := q)
      rw [pow_succ]; omega
    have hne : maxRank (q + 1) ≠ 0 := by unfold maxRank; omega
    unfold rotPeriod maxRank at *
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, hne, ↓reduceIte]
    by_cases he : (2 ^ (q + 1) - 1 - budgetK (q + 1) r m) % 2 = 0
    · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]; omega
    · simp only [he, ne_eq, not_false_eq_true, ↓reduceIte]; omega

theorem protocol_eval (O : OracleDiagonal.Oracle) (q w r m t : Nat)
    (coins : Transcript (t * q)) :
    let z : Input := ⟨q, w, r, m, t, coins⟩
    protocol.eval (characteristic (thresholdLanguage O)) z =
      Bool.xor false ((rotation z).prediction (binaryValue (run (system O q w)))) := by
  intro z
  have hv : binaryValue (run (system O q w)) ≤ (rotation z).a := by
    have hlt := binary_bound (run (system O q w))
    change _ ≤ 2 ^ q - 1
    omega
  have hcap : (rotation z).count + 1 ≤ balancedCapacity r m := by
    have hc : (rotation z).count ≤ budgetK q r m := by
      unfold rotation sampleRotation
      exact rotAt_count_le _ _ _ _
    have hp := balancedCapacity_pos r m
    have hm' : budgetK q r m ≤ balancedCapacity r m - 1 := min_le_right _ _
    omega
  exact breakpointProtocol_eval (A := Input) (fun z : Input => z.r) (fun z : Input => z.m)
    rotation (fun (z : Input) k => encodeQuery z.w (binaryTranscript z.q k))
    (fun _ : Input => false) (characteristic (thresholdLanguage O)) z
    (v := binaryValue (run (system O q w))) hv hcap
    (fun k _ hk2 => by
      have hklt : k < 2 ^ q := by
        have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        change k ≤ 2 ^ q - 1 at hk2
        omega
      change characteristic (thresholdLanguage O) (encodeQuery w (binaryTranscript q k)) =
        decide (k ≤ binaryValue (run (system O q w)))
      unfold characteristic
      rw [decide_eq_decide, thresholdLanguage_iff_le, binaryValue_encode, Nat.mod_eq_of_lt hklt])

theorem protocol_success (O : OracleDiagonal.Oracle) (q w r m t : Nat) :
    let a := maxRank q
    let K := budgetK q r m
    let rem := 2 ^ q - rotPeriod a K
    |prob (fun coins : Transcript (t * q) =>
        protocol.eval (characteristic (thresholdLanguage O)) ⟨q, w, r, m, t, coins⟩ =
          lastBit q (run (system O q w))) - optimalSuccess a K| ≤
      ((rem : ℝ) / (2 : ℝ) ^ q) ^ t := by
  have hper_le : rotPeriod (maxRank q) (budgetK q r m) ≤ 2 ^ q := by
    have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    unfold rotPeriod maxRank; split <;> [omega; split <;> omega]
  have hlast : lastBit q (run (system O q w)) =
      Bool.xor false (binaryValue (run (system O q w)) % 2 == 1) := by
    simp [lastBit_eq_parity]
  have hfn : (fun coins : Transcript (t * q) =>
        protocol.eval (characteristic (thresholdLanguage O)) ⟨q, w, r, m, t, coins⟩ =
          lastBit q (run (system O q w))) =
      (fun coins =>
        Bool.xor false ((sampleRotation (maxRank q) (budgetK q r m) q t
          (min_le_left _ _) hper_le coins).prediction (binaryValue (run (system O q w)))) =
          Bool.xor false (binaryValue (run (system O q w)) % 2 == 1)) := by
    funext coins
    rw [protocol_eval, hlast]
    rfl
  rw [hfn]
  exact sampleRotation_prob (maxRank q) (budgetK q r m) q t
    (binaryValue (run (system O q w))) (min_le_left _ _) hper_le false

/-- End-to-end §10.7 (Q3) simulator: combines the exact same `MultiRoundSim`
machinery (breakpoint indexing, bounded rejection sampling, and balanced batch
scheduling) with a single uniform polynomial-time `NP^O` verifier `V` checking
`WitnessBreakpoint.accepts` on `WitnessBreakpoint.request`. -/
theorem simulator_machine :
    ∃ (TM : Machine) (clock : Polynomial Nat) (V : Machine) (vClock : Polynomial Nat),
      protocol.Simulates TM clock encodeInput ∧
      verifierProtocol.Simulates V vClock encodeVerifierInput ∧
      (∀ (O : OracleDiagonal.Oracle) {q : Nat} (w : Nat) (cut : Transcript q),
        (thresholdLanguage O (encodeQuery w cut) ↔ (query q w (binaryValue cut)).truth O) ∧
        (thresholdLanguage O (encodeQuery w cut) ↔
          ∃ (x : Transcript q) (z : Transcript (q * w)),
            verifierProtocol.eval O ⟨q, w, cut, x, z⟩ = true)) ∧
      (∀ (O : OracleDiagonal.Oracle) (q w r m t : Nat),
        let H := thresholdLanguage O
        let OH := characteristic H
        let a := maxRank q
        let K := budgetK q r m
        let rem := 2 ^ q - rotPeriod a K
        (∀ coins : Transcript (t * q),
          let z : Input := ⟨q, w, r, m, t, coins⟩
          (protocol.batches OH z).length = r ∧
          protocol.totalQueries OH z ≤ m ∧
          ∀ word ∈ (protocol.batches OH z).flatten,
            ∃ cut : Transcript q, word = encodeQuery w cut ∧ 1 ≤ binaryValue cut ∧
              (H word ↔ (query q w (binaryValue cut)).truth O)) ∧
        |prob (fun coins : Transcript (t * q) =>
            protocol.eval OH ⟨q, w, r, m, t, coins⟩ = lastBit q (run (system O q w))) -
            optimalSuccess a K| ≤ ((rem : ℝ) / (2 : ℝ) ^ q) ^ t ∧
        ((rem : ℝ) / (2 : ℝ) ^ q) ^ t ≤ (1 / 2 : ℝ) ^ t ∧
        rem = if q = 0 ∨ (a - K) % 2 ≠ 0 then 0 else 1) := by
  obtain ⟨TM, clock, hTM⟩ := compile_machine protocol_clocked
  obtain ⟨V, vClock, hV⟩ := compile_machine verifierProtocol_clocked
  refine ⟨TM, clock, V, vClock, hTM, hV, fun O q w cut => ?_, fun O q w r m t => ?_⟩
  · refine ⟨thresholdLanguage_iff_truth O w cut, (thresholdLanguage_iff_certificate O w cut).trans ?_⟩
    constructor <;> rintro ⟨x, z, h⟩ <;> refine ⟨x, z, ?_⟩
    · simp only [Protocol.eval, Protocol.run, verifierProtocol, decide_eq_true_eq]
      exact ⟨h.1, fun i hi => by simpa using h.2 i hi⟩
    · simp only [Protocol.eval, Protocol.run, verifierProtocol, decide_eq_true_eq] at h
      exact ⟨h.1, fun i hi => by simpa using h.2 i hi⟩
  · dsimp only
    let H := thresholdLanguage O
    let OH := characteristic H
    let a := maxRank q
    let K := budgetK q r m
    let rem := 2 ^ q - rotPeriod a K
    obtain ⟨hrem_eq, hrem_half⟩ := rejection_count q r m
    refine ⟨fun coins => ⟨?_, ?_, ?_⟩, protocol_success O q w r m t, ?_, hrem_eq⟩
    · exact breakpointProtocol_batches_length ..
    · exact breakpointProtocol_query_budget ..
    · intro word hword
      obtain ⟨j, _, rfl, h1, h2⟩ := breakpointProtocol_queries_mem
        (fun z : Input => z.r) (fun z : Input => z.m) rotation
        (fun (z : Input) k => encodeQuery z.w (binaryTranscript z.q k)) (fun _ : Input => false)
        OH _ hword
      let k := (rotation ⟨q, w, r, m, t, coins⟩).pick j
      have hlt : k < 2 ^ q := by
        have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        change k ≤ 2 ^ q - 1 at h2; omega
      have hbv : binaryValue (binaryTranscript q k) = k := by
        rw [binaryValue_encode, Nat.mod_eq_of_lt hlt]
      exact ⟨binaryTranscript q k, rfl, by omega, thresholdLanguage_iff_truth O w _⟩
    · have hp : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp.le)
      rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2), one_mul]
      have hrh : 2 * rem ≤ 2 ^ q := hrem_half
      have : (rem : ℝ) * 2 ≤ (2 : ℝ) ^ q := by exact_mod_cast (by omega : rem * 2 ≤ 2 ^ q)
      exact this

end NPOracle.Q3Simulator
