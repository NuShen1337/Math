import Theoretical.Machines.SAT.SATProgramFieldMonotoneRound

namespace NPOracle.SATProgramFieldMonotoneTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private theorem append_value (p q : List Bool) :
    FixedWidthCounterTM.value (q ++ p) = HistoryPairCounterTM.value p q := by
  induction q with
  | nil => simp [HistoryPairCounterTM.value,FixedWidthCounterTM.value]
  | cons b q ih =>
    simp only [List.cons_append,FixedWidthCounterTM.value,ih,HistoryPairCounterTM.value,List.length_cons,Nat.pow_succ]
    ring

private theorem pair_unique {p q a b : List Bool} (left : p.length = a.length) (right : q.length = b.length)
    (same : HistoryPairCounterTM.value p q = HistoryPairCounterTM.value a b) : p = a ∧ q = b := by
  have combined : q ++ p = b ++ a := FixedWidthCounterTM.word_unique (by simp [left,right])
    (by simpa only [append_value] using same)
  have first := congrArg (List.take q.length) combined
  have second := congrArg (List.drop q.length) combined
  rw [List.take_left,right,List.take_left] at first
  rw [List.drop_append_length,right,List.drop_append_length] at second
  exact ⟨second,first⟩

private def remaining (width : Nat) (p q : List Bool) : Nat :=
  2^(2*width)-HistoryPairCounterTM.value p q

private def badAfter (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries) (p q : List Bool) : Prop :=
  ∃ a b : List Bool, ∃ ha : a.length = i.val, ∃ hb : b.length = i.val,
    HistoryPairCounterTM.value p q ≤ HistoryPairCounterTM.value a b ∧ localVerdict G I i a b ha hb = false

private theorem remaining_pos {width : Nat} {p q : List Bool} (hp : p.length = width) (hq : q.length = width) :
    0 < remaining width p q := by
  have cap := HistoryPairCounterTM.value_bound (hp.trans hq.symm)
  rw [hq] at cap
  unfold remaining
  omega

private theorem next_remaining {width : Nat} {p q a b : List Bool} (hp : p.length = width) (hq : q.length = width)
    (next : HistoryPairCounterTM.next p q = some (a,b)) : remaining width p q = remaining width a b+1 := by
  have v := (HistoryPairCounterTM.next_spec next).2.2
  have pos := remaining_pos hp hq
  unfold remaining at *
  omega

private theorem next_badAfter (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries)
    {p q a b : List Bool} (hp : p.length = i.val) (hq : q.length = i.val)
    (pass : localVerdict G I i p q hp hq = true) (next : HistoryPairCounterTM.next p q = some (a,b)) :
    badAfter G I i p q ↔ badAfter G I i a b := by
  have v := (HistoryPairCounterTM.next_spec next).2.2
  constructor
  · rintro ⟨x,y,hx,hy,ord,bad⟩
    have diff : HistoryPairCounterTM.value p q ≠ HistoryPairCounterTM.value x y := by
      intro same
      obtain ⟨rfl,rfl⟩ := pair_unique (hp.trans hx.symm) (hq.trans hy.symm) same
      rw [pass] at bad
      cases bad
    exact ⟨x,y,hx,hy,by omega,bad⟩
  · rintro ⟨x,y,hx,hy,ord,bad⟩
    exact ⟨x,y,hx,hy,by omega,bad⟩

private theorem last_good (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries)
    {p q : List Bool} (hp : p.length = i.val) (hq : q.length = i.val)
    (pass : localVerdict G I i p q hp hq = true) (last : HistoryPairCounterTM.next p q = none) :
    ¬badAfter G I i p q := by
  rintro ⟨x,y,hx,hy,ord,bad⟩
  have lastVal := HistoryPairCounterTM.none_spec (hp.trans hq.symm) last
  have bound := HistoryPairCounterTM.value_bound (hx.trans hy.symm)
  rw [hq] at lastVal
  rw [hy] at bound
  have same : HistoryPairCounterTM.value p q = HistoryPairCounterTM.value x y := by omega
  obtain ⟨rfl,rfl⟩ := pair_unique (hp.trans hx.symm) (hq.trans hy.symm) same
  rw [pass] at bad
  cases bad

private theorem left_bound {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) (i : Fin I.queries) : i.val ≤ raw.length := by
  obtain ⟨h,_,read,count,_⟩ := ProgramRank.selected_raw_program parsed i
  have width : h.queries ≤ raw.length := by
    unfold RankHeaderTM.readHeader at read
    cases n : ThresholdEncoding.readUnary raw with
    | none => simp [n] at read
    | some u =>
      obtain ⟨q,rest⟩ := u
      have len := ThresholdEncoding.readUnary_length n
      by_cases fit : 2*(q*q) ≤ rest.length
      · simp [n,fit] at read
        subst h
        change q ≤ raw.length
        omega
      · simp [n,fit] at read
  exact i.isLt.le.trans (count ▸ width)

private theorem repeat_clock (rest cost : Nat) : cost+rest*cost = (rest+1)*cost := by ring

private theorem run_remaining (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries)
    (p q : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    ∃ c, Runs G (ready G header.circuits i.val pos neg p q) c
      (remaining i.val p q*roundTime G raw.length) ∧ c.l = none ∧
      (accepted c = true ↔ ¬badAfter G I i p q) := by
  have budget : roundTime G raw.length ≤ remaining i.val p q*roundTime G raw.length := by
    simpa using Nat.mul_le_mul_right (roundTime G raw.length) (remaining_pos hp hq)
  cases test : localVerdict G I i p q hp hq with
  | false =>
    have ran := run_round_reject G parsed headed i p q hp hq test
    have bad : badAfter G I i p q := ⟨p,q,hp,hq,le_rfl,test⟩
    exact ⟨_,widen G ran budget,rfl,by simpa [accepted,stopped] using bad⟩
  | true =>
    cases atEnd : HistoryPairCounterTM.next p q with
    | none =>
      have ran := run_round_done G parsed headed i (left_bound parsed i) p q hp hq test atEnd
      exact ⟨_,widen G ran budget,rfl,by simpa [accepted,stopped] using last_good G I i hp hq test atEnd⟩
    | some pair =>
      obtain ⟨a,b⟩ := pair
      have ⟨ha,hb,_⟩ := HistoryPairCounterTM.next_spec atEnd
      have progress := next_remaining hp hq atEnd
      have head := run_round_next G parsed headed i (left_bound parsed i) p q a b hp hq test atEnd
      obtain ⟨c,tail,halt,correct⟩ := run_remaining G parsed headed i a b (ha.trans hp) (hb.trans hq)
      have whole := follow G head tail
      rw [repeat_clock,← progress] at whole
      rw [← next_badAfter G I i hp hq test atEnd] at correct
      exact ⟨c,whole,halt,correct⟩
  termination_by remaining i.val p q
  decreasing_by omega

private theorem zero_order (width : Nat) : HistoryPairCounterTM.value (List.replicate width false)
    (List.replicate width false) = 0 := by
  simp [HistoryPairCounterTM.value,FixedWidthCounterTM.value_zeros]

private theorem as_of {n : Nat} (h : Transcript n) :
    asHistory (List.ofFn h) List.length_ofFn = h := by
  funext k
  simp [asHistory]

private theorem no_bad_zero (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries) :
    (¬badAfter G I i (List.replicate i.val false) (List.replicate i.val false)) ↔
      ∀ p q : History i, ProgramRank.historyPairBit G I i p q = true := by
  constructor
  · intro h p q
    cases eq : ProgramRank.historyPairBit G I i p q with
    | true => rfl
    | false =>
      have bad : localVerdict G I i (List.ofFn p) (List.ofFn q) List.length_ofFn List.length_ofFn = false := by
        simpa [localVerdict,as_of] using eq
      exact False.elim (h ⟨List.ofFn p,List.ofFn q,List.length_ofFn,List.length_ofFn,by rw [zero_order]; omega,bad⟩)
  · intro h
    rintro ⟨p,q,hp,hq,_,bad⟩
    exact Bool.noConfusion ((h (asHistory p hp) (asHistory q hq)).symm.trans bad)

theorem fieldPairClock (G : Generator) (width length : Nat) (le : width ≤ length) :
    2^(2*width)*roundTime G length ≤ 2^(2*length)*roundTime G length :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-- Starting with the decoded field stream, the selected field index, and
its two sign rows, a single finite machine checks every pair of histories
by incrementing two fixed-width counters. It halts on the first violation
or when the pair counter overflows. -/
theorem run_field_monotone (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits i.val pos neg)
      (some c) (2^(2*raw.length)*roundTime G raw.length)) ∧ c.l = none ∧
      (accepted c = true ↔ ∀ p q : History i,
        LocalLE I.signs.graph i p q → ProgramRank.system G I i p → ProgramRank.system G I i q) := by
  obtain ⟨c,run,halt,value⟩ := run_remaining G parsed headed i (List.replicate i.val false)
    (List.replicate i.val false) List.length_replicate List.length_replicate
  simp only [remaining,zero_order,Nat.sub_zero] at run
  refine ⟨c,widen G run (fieldPairClock G _ _ (left_bound parsed i)),halt,?_⟩
  rw [value,no_bad_zero]
  simp only [ProgramRank.historyPairBit,CertificateVerifier.implies_true,CertificateVerifier.local_correct,
    ProgramRank.localBit_correct]

end

end NPOracle.SATProgramFieldMonotoneTM
