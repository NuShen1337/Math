import Theoretical.Machines.SAT.SATUniformMatrixBank

namespace NPOracle.SATUniformMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks BatchAdvice

noncomputable section

private abbrev RunsIn (G R : Generator) (coins calls : Polynomial Nat) (a b : Cfg G R coins calls) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G R coins calls).step a (some b) n)

private theorem one (G R : Generator) (coins calls : Polynomial Nat) {a b : Cfg G R coins calls} (h : (machine G R coins calls).step a = some b) :
    RunsIn G R coins calls a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G R : Generator) (coins calls : Polynomial Nat) {a b c : Cfg G R coins calls} {m n : Nat} (h : RunsIn G R coins calls a b m) (g : RunsIn G R coins calls b c n) :
    RunsIn G R coins calls a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G R coins calls).step m n a b (some c) first next⟩

private theorem lift_run (G R : Generator) (coins calls : Polynomial Nat) (word first second third : List Bool)
    (bit : Bool) (h : SATBlockMatrixTM.returns G R coins calls word first second third bit) :
    returns G R coins calls word first second third bit := by
  let P := sizes G coins calls
  let t := seed G R first second third
  have prep := StackPhaseLink.embed_run (preparePhase G R coins calls) (prepare_inj G R coins calls)
    (fun _ => rfl) t (UnaryScheduleTM.instructions P) (instructions G R coins calls) (fun _ => rfl)
      (UnaryScheduleTM.run_schedule P word)
  have switch := handoff G R coins calls word first second third
  obtain ⟨d,checked,stop,out⟩ := h
  let work := loaded G R coins calls word first second third
  have main := StackPhaseLink.embed_run (corePhase G R coins calls) (core_inj G R coins calls)
    (fun _ => rfl) work (SATBlockMatrixTM.instructions G R) (instructions G R coins calls) (fun _ => rfl) checked
  let result := StackPhaseLink.place (corePhase G R coins calls) work d.stk
  let done : Cfg G R coins calls := ⟨none,.inl none,result⟩
  have finish : (machine G R coins calls).step (StackPhaseLink.image (corePhase G R coins calls) work d) =
      some done := by
    change TM2.step (instructions G R coins calls) (StackPhaseLink.image (corePhase G R coins calls) work d) = some done
    unfold StackPhaseLink.image
    rw [stop]
    rfl
  have startRun := follow G R coins calls prep (one G R coins calls switch)
  have all := follow G R coins calls (follow G R coins calls startRun main) (one G R coins calls finish)
  have same : result (answerTape G R) = d.stk (SATBlockMatrixTM.answerTape G R) :=
    StackPhaseLink.place_here (corePhase G R coins calls) (core_inj G R coins calls) work d.stk
      (SATBlockMatrixTM.answerTape G R)
  unfold returns
  simp only [timeBound, Polynomial.eval_add, Polynomial.eval_C]
  exact ⟨done,all,rfl,same.trans out⟩

private theorem stopped (G R : Generator) (coins calls : Polynomial Nat) (c : Cfg G R coins calls) (halt : c.l = none) :
    (machine G R coins calls).step c = none := by
  change TM2.step (instructions G R coins calls) c = none
  cases c
  cases halt
  rfl

private theorem unique (G R : Generator) (coins calls : Polynomial Nat) (word first second third : List Bool)
    {a b : Bool} (h : returns G R coins calls word first second third a)
    (k : returns G R coins calls word first second third b) : a = b := by
  obtain ⟨c,⟨h⟩,halt,bit⟩ := h
  obtain ⟨d,⟨k⟩,stop,out⟩ := k
  let entry := start G R coins calls word first second third
  have hc : c ∈ StateTransition.eval (machine G R coins calls).step entry :=
    mem_eval.mpr ⟨reaches_of_evalsTo _ h.toEvalsTo,stopped G R coins calls c halt⟩
  have hd : d ∈ StateTransition.eval (machine G R coins calls).step entry :=
    mem_eval.mpr ⟨reaches_of_evalsTo _ k.toEvalsTo,stopped G R coins calls d stop⟩
  rw [Part.mem_unique hc hd, out] at bit
  exact (List.cons.inj bit).1.symm

theorem returns_iff (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) (bit : Bool),
    returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) bit ↔
      check s (uniformQuery G coins calls word) out first second third = bit := by
  dsimp only
  intro out output first second third bit
  have run := lift_run G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) _
    (SATBlockMatrixTM.run_matrix G R coins calls word out output first second third)
  constructor
  · exact fun h => unique G R coins calls word _ _ _ run h
  · rintro rfl; exact run

/-- One complementing transducer works for all input lengths. In both
quantifier orders the predicate observes a timed run on the raw blocks. -/
theorem dual_machines (R : Generator) :
    ∃ N : Generator, (∀ input b, R.generate input = [b] → N.generate input = [!b]) ∧
    ∀ (G : Generator) (coins calls : Polynomial Nat) (word : List Bool),
    let s := uniformLayout G coins calls word.length
    let query := uniformQuery G coins calls word
    ∀ (out : Output s) (answer : Bool),
      (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) true) ↔ answer = true) ∧
      ((∀ first : Transcript s.firstSize, ∃ second : Transcript s.secondSize, ∀ third : Transcript s.thirdSize,
        returns G N coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) false) ↔ answer = true) := by
  obtain ⟨N,neg,_⟩ := SATBlockMatrixTM.dual_machines R
  refine ⟨N,neg,?_⟩
  intro G coins calls word
  dsimp only
  intro out answer output error
  have both := generated_dual_binary_blocks G coins calls word out answer error
  have positive := returns_iff G R coins calls word out output
  have negative := returns_iff G N coins calls word (fun tape a => !(out tape a))
    (fun tape a => neg _ _ (output tape a))
  simpa only [positive,negative] using both

end

end NPOracle.SATUniformMatrixTM
