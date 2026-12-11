import Theoretical.Machines.SAT.SATExhaustiveWidth
import Theoretical.Machines.SAT.SATExhaustiveRound
import Theoretical.Machines.SAT.SATWitnessMalformed
import Theoretical.Machines.SAT.SATQueryEnumeration

namespace NPOracle.SATExhaustiveTM

open Turing StateTransition ThresholdEncoding

noncomputable section

private abbrev RunsIn (a b : Cfg) (k : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) k)

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) h g⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) :
    RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private def remaining (q : SATQueryCertificate.Query) (bits : List Bool) : Nat :=
  2^q.width - FixedWidthCounterTM.value bits

private def remainingSAT (q : SATQueryCertificate.Query) (bits : List Bool) : Prop :=
  ∃ w, w.length = q.width ∧ FixedWidthCounterTM.value bits ≤ FixedWidthCounterTM.value w ∧
    q.formula.eval (SATQueryCertificate.assignment q w) = true

private theorem query_width {word : List Bool} {q : SATQueryCertificate.Query}
    (decoded : SATQueryCertificate.read word = some q) : q.width ≤ word.length := by
  rw [SATQueryCertificate.read_exact decoded]
  simp only [SATQueryCertificate.encode,List.length_append,unary_length]
  omega

private theorem remaining_pos (q : SATQueryCertificate.Query) (bits : List Bool) (width : bits.length = q.width) :
    0 < remaining q bits := by
  have cap := FixedWidthCounterTM.value_bound bits
  rw [width] at cap
  unfold remaining
  omega

private theorem remaining_next (q : SATQueryCertificate.Query) (bits next : List Bool) (h : bits.length = q.width)
    (more : FixedWidthCounterTM.next bits = some next) : remaining q bits = remaining q next + 1 := by
  have pos := remaining_pos q bits h
  have value := (FixedWidthCounterTM.next_spec more).2
  unfold remaining at *
  omega

private theorem remaining_equiv (q : SATQueryCertificate.Query) (bits next : List Bool) (h : bits.length = q.width)
    (more : FixedWidthCounterTM.next bits = some next)
    (miss : q.formula.eval (SATQueryCertificate.assignment q bits) = false) :
    remainingSAT q bits ↔ remainingSAT q next := by
  have value := (FixedWidthCounterTM.next_spec more).2
  constructor
  · rintro ⟨w,width,ord,sat⟩
    have distinct : FixedWidthCounterTM.value bits ≠ FixedWidthCounterTM.value w := by
      intro same
      have eq := FixedWidthCounterTM.word_unique (h.trans width.symm) same
      rw [← eq,miss] at sat
      cases sat
    exact ⟨w,width,by omega,sat⟩
  · rintro ⟨w,width,ord,sat⟩
    exact ⟨w,width,by omega,sat⟩

private theorem remaining_exhausted (q : SATQueryCertificate.Query) (bits : List Bool) (h : bits.length = q.width)
    (last : FixedWidthCounterTM.next bits = none)
    (miss : q.formula.eval (SATQueryCertificate.assignment q bits) = false) :
    ¬ remainingSAT q bits := by
  rintro ⟨w,width,ord,sat⟩
  have cap := FixedWidthCounterTM.value_bound w
  have endValue := FixedWidthCounterTM.none_spec last
  rw [h] at endValue
  rw [width] at cap
  have eq := FixedWidthCounterTM.word_unique (h.trans width.symm) (by omega : _ = _)
  rw [← eq,miss] at sat
  cases sat

private theorem continue_clock (rest cost : Nat) : cost+rest*cost = (rest+1)*cost := by ring

private theorem run_remaining {word : List Bool} {q : SATQueryCertificate.Query}
    (decoded : SATQueryCertificate.read word = some q) (bits : List Bool) (width : bits.length = q.width) :
    ∃ c b, RunsIn (ready word bits) c (remaining q bits * cycleTime word.length) ∧
      c.l = none ∧ c.stk .answer = [b] ∧ (b = true ↔ remainingSAT q bits) := by
  have fit : bits.length ≤ word.length := width.trans_le (query_width decoded)
  obtain ⟨checked,actual,halt,out⟩ := SATWitnessVerificationTM.run_witness_value decoded bits width
  cases answer : q.formula.eval (SATQueryCertificate.assignment q bits) with
  | true =>
    rw [answer] at out
    obtain ⟨c,run,stopped,yes⟩ := run_round_halt word bits fit checked actual halt (Or.inr out)
    have enough := Nat.mul_le_mul_right (cycleTime word.length) (remaining_pos q bits width)
    rw [Nat.one_mul] at enough
    rw [out] at yes
    exact ⟨c,true,widen run enough,stopped,yes,
      ⟨fun _ => ⟨bits,width,le_rfl,answer⟩,fun _ => rfl⟩⟩
  | false =>
    rw [answer] at out
    cases h : FixedWidthCounterTM.next bits with
    | none =>
      obtain ⟨c,run,stopped,no⟩ := run_round_exhausted word bits fit checked actual halt out h
      have enough := Nat.mul_le_mul_right (cycleTime word.length) (remaining_pos q bits width)
      rw [Nat.one_mul] at enough
      have logical : false = true ↔ remainingSAT q bits := by
        constructor
        · intro impossible
          cases impossible
        · intro sat
          exact False.elim (remaining_exhausted q bits width h answer sat)
      exact ⟨c,false,widen run enough,stopped,no,logical⟩
    | some next =>
      have nextWidth := (FixedWidthCounterTM.next_spec h).1.trans width
      have first := run_round_next word bits next fit checked actual halt out h
      obtain ⟨c,b,rest,stopped,result,sat⟩ := run_remaining decoded next nextWidth
      have both := follow first rest
      rw [continue_clock,← remaining_next q bits next width h] at both
      exact ⟨c,b,both,stopped,result,sat.trans (remaining_equiv q bits next width h answer).symm⟩
termination_by remaining q bits
decreasing_by rw [remaining_next q bits next width h]; omega

private theorem scan_start {word : List Bool} {q : SATQueryCertificate.Query}
    (decoded : SATQueryCertificate.read word = some q) :
    Nonempty (EvalsToInTime machine.step (initList machine word)
      (some (ready word (List.replicate q.width false))) (2*word.length+3)) := by
  have parsed : readUnary word = some (q.width,encodeFormula q.formula) := by
    rw [SATQueryCertificate.read_exact decoded,SATQueryCertificate.encode,readUnary_encode]
  exact run_width parsed

private theorem zeros_sat {word : List Bool} {q : SATQueryCertificate.Query}
    (decoded : SATQueryCertificate.read word = some q) :
    remainingSAT q (List.replicate q.width false) ↔ CircuitSATGeneratorTM.SAT word := by
  rw [SATQueryCertificate.sat_iff_read]
  simp only [decoded,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨w,_,_,out⟩
    exact ⟨SATQueryCertificate.assignment q w,out⟩
  · rintro ⟨x,out⟩
    have eq : SATQueryCertificate.assignment q (List.ofFn x) = x := by
      funext i
      simp [SATQueryCertificate.assignment,i.isLt]
    exact ⟨List.ofFn x,List.length_ofFn,by simp [FixedWidthCounterTM.value_zeros],by rw [eq,out]⟩

private theorem initial_budget (length width cost : Nat) (h : width ≤ length) :
    2*length+3 + 2^width*cost ≤ 2*length+3 + 2^length*cost :=
  Nat.add_le_add_left (Nat.mul_le_mul_right cost (Nat.pow_le_pow_right (by decide : 0 < 2) h)) _

private theorem malformed_budget (length cost : Nat) : 2*length+3+cost ≤ 2*length+3+2^length*cost := by
  have nonzero : 1 ≤ 2^length := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  exact Nat.add_le_add_left (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right cost nonzero) _

/-- From the standard raw query input, one ordinary finite machine
enumerates all fixed-width assignments as needed and halts with the SAT
truth value. The clock includes initialization, every verifier invocation,
work-tape clearing, and the counter transitions. -/
theorem run_decision (word : List Bool) :
    ∃ c b, Nonempty (EvalsToInTime machine.step (initList machine word) (some c) (timeBound word.length)) ∧
      c.l = none ∧ c.stk .answer = [b] ∧ (b = true ↔ CircuitSATGeneratorTM.SAT word) := by
  cases decoded : SATQueryCertificate.read word with
  | some q =>
    have a := scan_start decoded
    obtain ⟨c,b,run,halt,out,sat⟩ := run_remaining decoded (List.replicate q.width false) List.length_replicate
    simp only [remaining,FixedWidthCounterTM.value_zeros,Nat.sub_zero] at run
    exact ⟨c,b,widen (follow a run) (initial_budget _ _ _ (query_width decoded)),
      halt,out,sat.trans (zeros_sat decoded)⟩
  | none =>
    have unsat : ¬CircuitSATGeneratorTM.SAT word := by
      rw [SATQueryCertificate.sat_iff_read]
      simp [decoded]
    have falseIff : (false = true ↔ CircuitSATGeneratorTM.SAT word) := by simp [unsat]
    cases parsed : readUnary word with
    | none =>
      obtain ⟨c,h,stop,out⟩ := run_missing_width word parsed
      exact ⟨c,false,widen h (by unfold timeBound; omega),stop,out,falseIff⟩
    | some pair =>
      obtain ⟨n,body⟩ := pair
      let bits := List.replicate n false
      have width : bits.length ≤ word.length := by
        rw [List.length_replicate,readUnary_length parsed]
        omega
      obtain ⟨checked,run,stop,no⟩ := SATWitnessVerificationTM.run_invalid_query word bits decoded
      obtain ⟨c,found,halt,out⟩ := run_round_halt word bits width checked run stop (Or.inl no)
      refine ⟨c,false,widen (follow (run_width parsed) found) (malformed_budget _ _),halt,?_,falseIff⟩
      rw [no] at out
      exact out

theorem run_decideWord (word : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine word) (some c) (timeBound word.length)) ∧
      c.l = none ∧ c.stk .answer = [SATQueryCertificate.decideWord word] := by
  obtain ⟨c,b,run,halt,out,sat⟩ := run_decision word
  have eq : b = SATQueryCertificate.decideWord word :=
    Bool.eq_iff_iff.mpr (sat.trans (SATQueryCertificate.decides_sat word).symm)
  exact ⟨c,run,halt,out.trans (congrArg (fun r => [r]) eq)⟩

end

end NPOracle.SATExhaustiveTM
