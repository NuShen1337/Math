import Theoretical.Machines.SAT.SATMatrixCopyBank

namespace NPOracle.SATMatrixCopyTM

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

private theorem copy_run (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat) (second : Bool) :
    RunsIn G R
      ⟨some (.inl (second,0,false)),.inl none,stage G R x yes mask witness width second⟩
      ⟨some (.inr (.inr (some second))),.inl none,filled G R x yes mask witness width second⟩
      (6 * (2 * (size x + 1)) + 1) := by
  have bounded (k : Field) : (raw x k).length ≤ size x := by
    cases k <;> simp only [raw, List.length_replicate, size] <;> omega
  have copy := StackSnapshotTM.run_snapshot (Γ := Cell) fields (by decide) .word .answers (raw x)
    (fun _ => []) (size x) bounded
  have targets : StackSnapshotTM.targets fields (raw x) (fun _ => []) = raw x := by
    funext k
    have h : k ∈ fields := by cases k <;> simp [fields]
    simp only [StackSnapshotTM.targets, h, ite_true, List.append_nil]
  rw [targets] at copy
  let t := stage G R x yes mask witness width second
  have run := StackPhaseLink.embed_run (copyPhase G R second) (copy_inj G R second) (fun _ => rfl) t
    (StackSnapshotTM.instructions fields) (instructions G R) (fun _ => rfl) copy
  have first : StackPhaseLink.image (copyPhase G R second) t (beforeCopy x) =
      (⟨some (.inl (second,0,false)),.inl none,t⟩ : Cfg G R) :=
    congrArg (fun u => (⟨some (.inl (second,0,false)),.inl none,u⟩ : Cfg G R))
      (before_bank G R x yes mask witness width second)
  have last : StackPhaseLink.image (copyPhase G R second) t (afterCopy x) =
      (⟨some (.inr (.inr (some second))),.inl none,filled G R x yes mask witness width second⟩ : Cfg G R) :=
    congrArg (fun u => (⟨some (.inr (.inr (some second))),.inl none,u⟩ : Cfg G R))
      (after_bank G R x yes mask witness width second)
  rw [← last, ← first]
  exact run

private theorem core_inj (G R : Generator) : Function.Injective (corePhase G R).slot := fun _ _ => Sum.inl.inj

private theorem enter (G R : Generator) (s : Layout) (word coins answers yes mask witness : List Bool) :
    let x : Input := ⟨word,coins,answers,s.coins,s.calls,s.copies⟩
    let t := filled G R x yes mask witness s.witness true
    (machine G R).step ⟨some (.inr (.inr (some true))),.inl none,t⟩ =
      some (StackPhaseLink.image (corePhase G R) t (AdaptiveSATMatrixTM.start G R s word coins answers yes mask witness)) := by
  let x : Input := ⟨word,coins,answers,s.coins,s.calls,s.copies⟩
  let t := filled G R x yes mask witness s.witness true
  let initial := AdaptiveSATMatrixTM.start G R s word coins answers yes mask witness
  have same : StackPhaseLink.place (corePhase G R) t initial.stk = t := by
    apply StackPhaseLink.place_agrees _ (core_inj G R)
    · intro k
      rcases k with ((k | (k | u)) | (k | u)) <;> rfl
    · exact fun _ _ => rfl
  exact congrArg (fun u => some (⟨some ((corePhase G R).label (Core G R).main),
    .inr (Core G R).initialState,u⟩ : Cfg G R)) same.symm

private theorem run_inputs (G R : Generator) (s : Layout) (word coins answers yes mask witness : List Bool)
    (result : Bool) (clock : Nat)
    (verified : ∃ c : AdaptiveSATMatrixTM.Cfg G R,
      Nonempty (EvalsToInTime (Core G R).step (AdaptiveSATMatrixTM.start G R s word coins answers yes mask witness)
        (some c) clock) ∧ c.l = none ∧ c.stk (AdaptiveSATMatrixTM.answerTape G R) = [result]) :
    let x : Input := ⟨word,coins,answers,s.coins,s.calls,s.copies⟩
    ∃ c : Cfg G R, RunsIn G R (start G R s word coins answers yes mask witness) c (24 * (size x + 1) + 5 + clock) ∧
      c.l = none ∧ c.stk (answerTape G R) = [result] := by
  let x : Input := ⟨word,coins,answers,s.coins,s.calls,s.copies⟩
  let t := filled G R x yes mask witness s.witness true
  have first := copy_run G R x yes mask witness s.witness false
  have second := copy_run G R x yes mask witness s.witness true
  have switch : (machine G R).step
      (⟨some (.inr (.inr (some false))),.inl none,filled G R x yes mask witness s.witness false⟩ : Cfg G R) =
      some (⟨some (.inl (true,0,false)),.inl none,stage G R x yes mask witness s.witness true⟩ : Cfg G R) := rfl
  have prep := follow G R (follow G R (follow G R first (one G R switch)) second)
    (one G R (enter G R s word coins answers yes mask witness))
  obtain ⟨c,run,halt,bit⟩ := verified
  have check := StackPhaseLink.embed_run (corePhase G R) (core_inj G R) (fun _ => rfl) t
    (Core G R).m (instructions G R) (fun _ => rfl) run
  let out := StackPhaseLink.place (corePhase G R) t c.stk
  let done : Cfg G R := ⟨none,.inl none,out⟩
  have finish : (machine G R).step (StackPhaseLink.image (corePhase G R) t c) = some done := by
    change TM2.step (instructions G R) (StackPhaseLink.image (corePhase G R) t c) = some done
    unfold StackPhaseLink.image
    rw [halt]
    rfl
  have full := follow G R (follow G R prep check) (one G R finish)
  have time : 6 * (2 * (size x + 1)) + 1 + 1 + (6 * (2 * (size x + 1)) + 1) + 1 + clock + 1 =
      24 * (size x + 1) + 5 + clock := by omega
  rw [time] at full
  have outBit : out (answerTape G R) = c.stk (AdaptiveSATMatrixTM.answerTape G R) :=
    StackPhaseLink.place_here (corePhase G R) (core_inj G R) t c.stk (Core G R).k₁
  exact ⟨done,full,rfl,outBit.trans bit⟩

open Polynomial in
private theorem eval_time (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots),
    let x : Input := ⟨word,AdaptiveSATShiftTM.packed s tapes,List.ofFn trace,s.coins,s.calls,s.copies⟩
    (timeBound G R coins calls).eval word.length =
      24 * (size x + 1) + 5 + (AdaptiveSATMatrixTM.matrixTime G R coins calls).eval word.length := by
  dsimp only
  intro tapes trace
  simp only [size, AdaptiveSATShiftTM.packed, List.length_ofFn]
  simp only [timeBound, Layout.tapeSize, Layout.slots,
    Layout.copies, Layout.half, uniformLayout, eval_add, eval_mul, eval_C, eval_X]

/-- From one copy of each selected row, the controller distributes the
shared inputs, runs all three tests, and returns the exact matrix bit. -/
theorem run_matrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    let (random, rest) := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
    let (traces, witnesses) := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) rest
    let (choice, tail) := readPair (m := s.shifts) (n := s.slots + s.witness) third
    let (mask, candidate) := readPair (m := s.slots) (n := s.witness) tail
    let j := (selected choice).getD ⟨0, Nat.zero_lt_succ _⟩
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
      (start G R s word (AdaptiveSATShiftTM.packed s (readTapes s random * readShifts s first j))
        (List.ofFn (readTable traces j)) (List.ofFn (readTable witnesses j)) (List.ofFn mask) (List.ofFn candidate))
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
  have observed := AdaptiveSATMatrixTM.run_selected_matrix G R coins calls word out output first second third
  have done := run_inputs G R s word (AdaptiveSATShiftTM.packed s shifted) (List.ofFn trace) (List.ofFn yes)
    (List.ofFn response.1) (List.ofFn response.2) (check s (uniformQuery G coins calls word) out first second third)
    ((AdaptiveSATMatrixTM.matrixTime G R coins calls).eval word.length) observed
  rw [eval_time G R coins calls word shifted trace]
  exact done

end

end NPOracle.SATMatrixCopyTM
