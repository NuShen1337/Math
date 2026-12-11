import Theoretical.Machines.SAT.SATTableMatrixBank

namespace NPOracle.SATTableMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private abbrev RunsIn (G R : Generator) (a b : Cfg G R) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G R).step a (some b) n)

private theorem one (G R : Generator) {a b : Cfg G R} (h : (machine G R).step a = some b) :
    RunsIn G R a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G R : Generator) {a b c : Cfg G R} {m n : Nat} (h : RunsIn G R a b m) (g : RunsIn G R b c n) :
    RunsIn G R a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G R).step m n a b (some c) first next⟩

open Polynomial in
private theorem eval_time (G R : Generator) (coins calls : Polynomial Nat) (n : Nat) :
    (timeBound G R coins calls).eval n = SATSelectBundleTM.timeBound (uniformLayout G coins calls n) +
      1 + (SATMatrixCopyTM.timeBound G R coins calls).eval n + 1 := by
  simp only [timeBound, SATSelectBundleTM.timeBound, FirstSetBitTM.timeBound, Layout.shifts,
    Layout.tapeSize, Layout.slots, Layout.copies, Layout.half, uniformLayout, eval_add, eval_mul,
    eval_C, eval_X, eval_comp]

/-- The matrix runs on complete tables and raw masks. It selects the rows,
translates the coins and distributes the shared data before checking the votes,
positive claims and possible refutation. -/
theorem run_matrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    let (random, rest) := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
    let (traces, witnesses) := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) rest
    let (choice, tail) := readPair (m := s.shifts) (n := s.slots + s.witness) third
    let (mask, candidate) := readPair (m := s.slots) (n := s.witness) tail
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
      (start G R s word (List.ofFn first) (List.ofFn random) (List.ofFn traces) (List.ofFn witnesses)
        (List.ofFn choice) (List.ofFn mask) (List.ofFn candidate))
      (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := by
  dsimp only
  intro out output first second third
  let s := uniformLayout G coins calls word.length
  let randomRest := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
  let tables := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) randomRest.2
  let choice := readPair (m := s.shifts) (n := s.slots + s.witness) third
  let response := readPair (m := s.slots) (n := s.witness) choice.2
  let j := (selected choice.1).getD ⟨0, Nat.zero_lt_succ _⟩
  let shifted := readTapes s randomRest.1 * readShifts s first j
  let trace := readTable tables.1 j
  let yes := readTable tables.2 j
  let mask := List.ofFn response.1
  let cand := List.ofFn response.2
  let t := saved G R s word mask cand
  obtain ⟨c,run,halt,x,y,z⟩ := SATSelectBundleTM.run_bundle s choice.1 first randomRest.1 tables.1 tables.2
  have prep := StackPhaseLink.embed_run (selectPhase G R) (select_inj G R) (fun _ => rfl) t
    SATSelectBundleTM.instructions (instructions G R) (fun _ => rfl) run
  have switch := handoff G R s word (AdaptiveSATShiftTM.packed s shifted) (List.ofFn trace)
    (List.ofFn yes) mask cand c halt x y z
  obtain ⟨d,checked,stop,bit⟩ := SATMatrixCopyTM.run_matrix G R coins calls word out output first second third
  let work := afterSelect G R s word mask cand c
  have checkRun := StackPhaseLink.embed_run (corePhase G R) (core_inj G R) (fun _ => rfl) work
    (SATMatrixCopyTM.instructions G R) (instructions G R) (fun _ => rfl) checked
  let result := StackPhaseLink.place (corePhase G R) work d.stk
  let done : Cfg G R := ⟨none,.inl (.inl none),result⟩
  have finish : (machine G R).step (StackPhaseLink.image (corePhase G R) work d) = some done := by
    change TM2.step (instructions G R) (StackPhaseLink.image (corePhase G R) work d) = some done
    unfold StackPhaseLink.image
    rw [stop]
    rfl
  have all := follow G R (follow G R (follow G R prep (one G R switch)) checkRun) (one G R finish)
  rw [eval_time]
  have same : result (answerTape G R) = d.stk (SATMatrixCopyTM.answerTape G R) :=
    StackPhaseLink.place_here (corePhase G R) (core_inj G R) work d.stk (SATMatrixCopyTM.answerTape G R)
  exact ⟨done,all,rfl,same.trans bit⟩

end

end NPOracle.SATTableMatrixTM
