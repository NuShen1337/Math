import Theoretical.Machines.SAT.SATReportTMStep
import Theoretical.Machines.SAT.SATClaimScanTM
import Theoretical.Hierarchy.Advice.UnframedMajorityCompose

namespace NPOracle.SATReportTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private theorem majority_inj (R : Generator) : Function.Injective (majorityPhase R).slot :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

private theorem enter_majority (R : Generator) (word votes : List Bool) (coins calls : Nat) :
    (machine R).step (ready R word [] [] coins calls 0 votes) =
      some (StackPhaseLink.image (majorityPhase R) (bank R word [] [] coins calls 0 votes)
        (initList UnframedMajorityTM.machine votes)) := by
  let keep := bank R word [] [] coins calls 0 votes
  have placed : StackPhaseLink.place (majorityPhase R) keep (initList UnframedMajorityTM.machine votes).stk = keep := by
    apply StackPhaseLink.place_agrees _ (majority_inj R)
    · intro k
      cases k <;> rfl
    · exact fun _ _ => rfl
  exact congrArg (fun t => some (⟨some (.inr (.inr (.inl .scan))), .inr (.inr (false,none)), t⟩ : Cfg R))
    ((update_count R word [] [] coins calls 0 0 votes).trans placed.symm)

private theorem finish (R : Generator) (word votes : List Bool) (coins calls : Nat) :
    ∃ c : Cfg R, RunsIn R (ready R word [] [] coins calls 0 votes) c (2 * votes.length + 4) ∧ c.l = none ∧
      c.stk (answerTape R) = UnframedMajorityTM.output votes := by
  let keep := bank R word [] [] coins calls 0 votes
  let result := UnframedMajorityTM.output votes
  let last := haltList UnframedMajorityTM.machine result
  let t := StackPhaseLink.place (majorityPhase R) keep last.stk
  let done : Cfg R := ⟨none,.inl none,t⟩
  have majority := StackPhaseLink.embed_run (majorityPhase R) (majority_inj R) (fun _ => rfl) keep
    UnframedMajorityTM.instructions (instructions R) (fun _ => rfl) (UnframedMajorityTM.unframed_majority_clock votes)
  have close : (machine R).step (StackPhaseLink.image (majorityPhase R) keep last) = some done := rfl
  have full := follow R (follow R (one R (enter_majority R word votes coins calls)) majority) (one R close)
  have clock : 1 + UnframedMajorityTM.clock.eval votes.length + 1 = 2 * votes.length + 4 := by
    simp only [UnframedMajorityTM.clock, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [clock] at full
  exact ⟨done, full, rfl, StackPhaseLink.place_here (majorityPhase R) (majority_inj R) keep last.stk .answer⟩

private theorem run_indices (R : Generator) (s : Layout) (word : List Bool) (out : Output s)
    (output : ∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a])
    (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (indices : List (Fin s.copies))
    (votes : List Bool) :
    let coins := indices.flatMap fun i => tapeWord (tapes i)
    let bits := indices.flatMap fun i => List.ofFn (repeatedTranscript trace i)
    let response := indices.map fun i => out (tapes i) (repeatedTranscript trace i)
    RunsIn R (ready R word coins bits s.coins s.calls indices.length votes)
      (ready R word [] [] s.coins s.calls 0 (response.reverse ++ votes))
      (indices.length * stepTime R word.length s.coins s.calls) := by
  induction indices generalizing votes with
  | nil =>
    simp only [List.flatMap_nil,List.map_nil,List.length_nil,Nat.zero_mul,List.reverse_nil,List.nil_append]
    exact ⟨⟨⟨0,rfl⟩,le_rfl⟩⟩
  | cons i indices ih =>
    let random := tapeWord (tapes i)
    let bits := List.ofFn (repeatedTranscript trace i)
    let value := out (tapes i) (repeatedTranscript trace i)
    let coinsLeft := indices.flatMap fun k => tapeWord (tapes k)
    let answersLeft := indices.flatMap fun k => List.ofFn (repeatedTranscript trace k)
    have first := run_vote R word coinsLeft answersLeft random bits indices.length votes value
      (output (tapes i) (repeatedTranscript trace i))
    have rlen : random.length = s.coins := List.length_ofFn
    have blen : bits.length = s.calls := List.length_ofFn
    rw [rlen, blen] at first
    have full := follow R first (ih (value :: votes))
    have clock : stepTime R word.length s.coins s.calls + indices.length * stepTime R word.length s.coins s.calls =
        (indices.length + 1) * stepTime R word.length s.coins s.calls := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [clock] at full
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.flatMap_cons,List.length_cons]
    exact full

open Polynomial in
private theorem clock_eq (R : Generator) (coins calls : Polynomial Nat) (len : Nat) :
    (reportTime R coins calls).eval len = 2 * (coins.eval len + 100) *
      stepTime R len (coins.eval len) (calls.eval len) + (2 * (2 * (coins.eval len + 100)) + 4) := by
  simp only [reportTime, stepTime, SATReportFrameTM.timeBound, eval_C, eval_comp, eval_X, eval_add, eval_mul]
  ring

/-- Generate the output bit for every pair of actual input rows. The
finite majority machine consumes the accumulated votes in reverse order,
including the tie case. -/
theorem run_report (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots),
    ∃ c : Cfg R, Nonempty (EvalsToInTime (machine R).step
      (start R word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) s.coins s.calls s.copies)
      (some c) ((reportTime R coins calls).eval word.length)) ∧
      c.l = none ∧ c.stk (answerTape R) = [report s out tapes trace] := by
  dsimp only
  intro out output tapes trace
  let s := uniformLayout G coins calls word.length
  let votes := List.ofFn fun i => out (tapes i) (repeatedTranscript trace i)
  have front := run_indices R s word out output tapes trace (List.finRange s.copies) []
  dsimp only at front
  rw [SATClaimScanTM.packed_coins, SATClaimScanTM.packed_trace, List.length_finRange,
    ← List.ofFn_eq_map, List.append_nil] at front
  have size : votes.reverse.length = s.copies := by rw [List.length_reverse]; exact List.length_ofFn
  obtain ⟨c, last, stop, answer⟩ := finish R word votes.reverse s.coins s.calls
  rw [size] at last
  have time : (reportTime R coins calls).eval word.length =
      s.copies * stepTime R word.length s.coins s.calls + (2 * s.copies + 4) := clock_eq R coins calls word.length
  rw [time]
  refine ⟨c, follow R front last, stop, ?_⟩
  rw [answer, UnframedMajorityTM.output_on_even_stream s.half votes.reverse size]
  simp only [StrictMajorityTM.output, ThresholdEncoding.readUnary_encode, List.count_reverse]
  rfl

end

end NPOracle.SATReportTM
