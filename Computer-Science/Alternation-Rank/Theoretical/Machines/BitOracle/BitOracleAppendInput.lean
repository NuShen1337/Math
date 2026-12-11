import Theoretical.Machines.BitOracle.BitOracleAppendInputHandoff
import Theoretical.Machines.BitOracle.BitOracleAppendInputTrace
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.BitOracleAppendInput

open Turing StateTransition

variable {A : BitOracleTime.Machine} {B : FinTM2}
  {input : A.base.Γ A.base.k₀ = Bool} {output : A.base.Γ A.base.k₁ = Bool}
  {postInput : B.Γ B.k₀ = Bool} {postOutput : B.Γ B.k₁ ≃ Bool}
  {oracle : List Bool → Bool}

theorem oracle_source_visible (bits : List Bool) (c : A.base.Cfg) :
    (StackPhaseLink.image (oraclePhase A.base B) (duplicateEnd A.base B input bits).stk c).stk (.inl .source) = bits :=
  (oracle_other bits c _ (by rintro ⟨k, h⟩; cases h)).trans (duplicate_source bits)

theorem oracle_scratch_clear (bits : List Bool) (c : A.base.Cfg) :
    (StackPhaseLink.image (oraclePhase A.base B) (duplicateEnd A.base B input bits).stk c).stk (.inl .scratch) = [] :=
  (oracle_other bits c _ (by rintro ⟨k, h⟩; cases h)).trans (duplicate_scratch bits)

theorem oracle_post_clear (bits : List Bool) (c : A.base.Cfg) (k : B.K) :
    (StackPhaseLink.image (oraclePhase A.base B) (duplicateEnd A.base B input bits).stk c).stk (.inr (.inr k)) = [] :=
  (oracle_other bits c _ (by rintro ⟨j, h⟩; cases h)).trans (duplicate_post bits k)

theorem core_output (frame : Frame A.base B) (c : TM2.Cfg A.base.Γ A.base.Λ A.base.σ) :
    (StackPhaseLink.image (oraclePhase A.base B) frame c).stk (.inr (.inl A.base.k₁)) =
      c.stk A.base.k₁ :=
  StackPhaseLink.place_here _ (oracle_inj (A := A) (B := B)) frame c.stk A.base.k₁

theorem reply_scratch (frame : Frame A.base B) (answers : List Bool) :
    (replyEnd A.base B output postInput frame answers).stk (.inl .scratch) = [] :=
  StackPhaseLink.place_here _ (reply_inj (A := A) (B := B)) frame (StackCopyTM.final answers []).stk .scratch

theorem reply_target (frame : Frame A.base B) (answers : List Bool) :
    (replyEnd A.base B output postInput frame answers).stk (.inr (.inr B.k₀)) = asTape postInput answers := by
  have h := StackPhaseLink.place_here (replyPhase A.base B output postInput) (reply_inj (A := A) (B := B))
    frame (StackCopyTM.final answers []).stk .target
  change _ = asTape postInput (answers ++ []) at h
  rwa [List.append_nil] at h

theorem prepend_target (frame : Frame A.base B) (bits answers : List Bool) :
    (prependEnd A.base B postInput frame bits answers).stk (.inr (.inr B.k₀)) =
      asTape postInput (bits ++ answers) :=
  StackPhaseLink.place_here _ (prepend_inj (A := A) (B := B)) frame (StackCopyTM.final bits answers).stk .target

noncomputable def haltWith (c : Cfg A.base B) : Cfg A.base B :=
  ⟨none, .inl none, c.stk⟩

theorem halt_step (c : Cfg A.base B) (ready : c.l = some .finish) :
    Step input output postInput postOutput oracle c = some (haltWith c) := by
  rw [ordinary ready rfl, at_instruction ready]
  rfl

open Polynomial in
/-- The oracle computation runs on one copy of the original input. The
postprocessor receives the original raw input followed by all oracle output.
Every copy and phase transition is charged to the runtime. -/
theorem polynomial_append_input_trace {f g : List Bool → List Bool} {queries : List Bool → List (List Bool)}
    (core : BitOracleTime.Machine) (oracle : List Bool → Bool)
    (oracleTime replySize : Polynomial Nat)
    (oracleRun : BitOracleTime.TracedComputesIn core oracle oracleTime f queries)
    (replyBound : ∀ bits, (f bits).length ≤ replySize.eval bits.length)
    (input : core.base.Γ core.base.k₀ = Bool) (output : core.base.Γ core.base.k₁ = Bool)
    (inputEq : core.inputAlphabet = Equiv.cast input) (outputEq : core.outputAlphabet = Equiv.cast output)
    (post : TM2ComputableInPolyTime id id g) (postInput : post.tm.Γ post.tm.k₀ = Bool)
    (postInputEq : post.inputAlphabet = Equiv.cast postInput) :
    BitOracleTime.TracedComputesIn (machine core post.tm input output postInput post.outputAlphabet) oracle
      (oracleTime + post.time.comp (X + replySize) + C 4 * X + C 2 * replySize + C 11)
      (fun bits => g (bits ++ f bits)) queries := by
  intro bits
  let B := post.tm
  let answers := f bits
  obtain ⟨terminal, run, halted, hasAnswer⟩ := oracleRun bits
  have actualRun : BitOracleTime.TraceWithin (core.step oracle) core.queryAt
      (initList core.base (asTape input bits)) terminal (oracleTime.eval bits.length) (queries bits) := by
    have equal : bits.map core.inputAlphabet.symm = asTape input bits :=
      (congrArg (fun e : core.base.Γ core.base.k₀ ≃ Bool => bits.map e.symm) inputEq).trans (map_asTape input bits)
    exact equal ▸ run
  have outputAt : terminal.stk core.base.k₁ = asTape output answers := by
    have mapEq : (terminal.stk core.base.k₁).map (Equiv.cast output) = answers := by
      exact (congrArg (fun e : core.base.Γ core.base.k₁ ≃ Bool => (terminal.stk core.base.k₁).map e) outputEq).symm.trans hasAnswer
    exact (tape_asTape output (terminal.stk core.base.k₁)).symm.trans (congrArg (asTape output) mapEq)
  let duplicate := duplicateEnd core.base B input bits
  let oracleEnd := StackPhaseLink.image (oraclePhase core.base B) duplicate.stk terminal
  let copiedAnswers := replyEnd core.base B output postInput oracleEnd.stk answers
  let prepended := prependEnd core.base B postInput copiedAnswers.stk bits answers
  have rDuplicate : Traces input output postInput post.outputAlphabet oracle
      (initList (base core.base B input output postInput) bits) duplicate (2 * (bits.length + 1)) [] := by
    have start := duplicate_start (A := core) (B := B) (input := input) (output := output) (postInput := postInput) bits
    have copy := copy_trace (output := output) (postInput := postInput) (oracle := oracle)
      (postOutput := post.outputAlphabet) (duplicatePhase core.base B input)
      (duplicate_inj (A := core) (B := B)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => []) bits []
    exact start ▸ copy
  have rOracle := oracle_trace (input := input) (output := output) (postInput := postInput)
    (postOutput := post.outputAlphabet) duplicate.stk actualRun
  have enterReply : oracleEnd.l = some .enterReply := by
    simp only [oracleEnd, StackPhaseLink.image, halted, Option.elim_none, oraclePhase]
  have rReply := copy_trace (input := input) (oracle := oracle) (postOutput := post.outputAlphabet)
    (replyPhase core.base B output postInput) (reply_inj (A := core) (B := B))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) oracleEnd.stk answers []
  have enterPrepend : Step input output postInput post.outputAlphabet oracle copiedAnswers =
      some (StackPhaseLink.image (prependPhase core.base B postInput) copiedAnswers.stk (StackCopyTM.start bits answers)) := by
    apply enter_prepend rfl
    · have outside : ¬∃ k, (replyPhase core.base B output postInput).slot k = .inl .source := by
        rintro ⟨k, h⟩
        cases k <;> cases h
      exact (StackPhaseLink.place_other _ _ _ _ outside).trans (oracle_source_visible bits terminal)
    · exact reply_scratch oracleEnd.stk answers
    · exact reply_target oracleEnd.stk answers
  have rPrepend := copy_trace (input := input) (output := output) (oracle := oracle) (postOutput := post.outputAlphabet)
    (prependPhase core.base B postInput) (prepend_inj (A := core) (B := B))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) copiedAnswers.stk bits answers
  have enterPost : Step input output postInput post.outputAlphabet oracle prepended =
      some (StackPhaseLink.image (postPhase core.base B) prepended.stk (initList B (asTape postInput (bits ++ answers)))) := by
    apply enter_post rfl
    · exact prepend_target copiedAnswers.stk bits answers
    · intro k different
      have outsidePrepend : ¬∃ j, (prependPhase core.base B postInput).slot j = .inr (.inr k) := by
        rintro ⟨j, h⟩
        cases j with
        | source => cases h
        | scratch => cases h
        | target => exact different ((Sum.inr.inj (Sum.inr.inj h)).symm)
      have outsideReply : ¬∃ j, (replyPhase core.base B output postInput).slot j = .inr (.inr k) := by
        rintro ⟨j, h⟩
        cases j with
        | source => cases h
        | scratch => cases h
        | target => exact different ((Sum.inr.inj (Sum.inr.inj h)).symm)
      exact (StackPhaseLink.place_other _ _ _ _ outsidePrepend).trans
        ((StackPhaseLink.place_other _ _ _ _ outsideReply).trans (oracle_post_clear bits terminal k))
  let finalBits := (g (bits ++ answers)).map post.outputAlphabet.symm
  have postRun : Nonempty (TM2OutputsInTime B (asTape postInput (bits ++ answers))
      (some finalBits) (post.time.eval (bits ++ answers).length)) := by
    have equal : (bits ++ answers).map post.inputAlphabet.symm = asTape postInput (bits ++ answers) :=
      (congrArg (fun e : B.Γ B.k₀ ≃ Bool => (bits ++ answers).map e.symm) postInputEq).trans (map_asTape postInput _)
    exact equal ▸ ⟨post.outputsFun (bits ++ answers)⟩
  have rPost := ordinary_trace (input := input) (output := output) (postInput := postInput)
    (oracle := oracle) (postOutput := post.outputAlphabet) (postPhase core.base B) (post_inj (A := core) (B := B))
    (fun _ => rfl) (fun _ => rfl) B.m (fun _ => rfl) prepended.stk postRun
  have fromDup := rDuplicate.follow
    ((trace_quiet (l := .enterOracle) rfl rfl (enter_oracle bits)).follow
      (rOracle.follow (trace_quiet enterReply rfl (enter_reply enterReply answers
      ((core_output duplicate.stk terminal).trans outputAt)
      (oracle_scratch_clear bits terminal) (oracle_post_clear bits terminal B.k₀)))))
  let postEnd := StackPhaseLink.image (postPhase core.base B) prepended.stk (haltList B finalBits)
  have runAll := fromDup.follow (rReply.follow
    ((trace_quiet (l := .enterPrepend) rfl rfl enterPrepend).follow (rPrepend.follow
      ((trace_quiet (l := .enterPost) rfl rfl enterPost).follow
        (rPost.follow (trace_quiet (l := .finish) rfl rfl (halt_step (input := input) (output := output)
          (postInput := postInput) (oracle := oracle) (postOutput := post.outputAlphabet) postEnd rfl)))))))
  refine ⟨haltWith postEnd, ?_, rfl, ?_⟩
  · have timeAt : post.time.eval (bits ++ answers).length ≤ post.time.eval (bits.length + replySize.eval bits.length) :=
      RawSATBatch.nat_polynomial_eval_monotone post.time (by
        simp only [List.length_append]
        exact Nat.add_le_add_left (replyBound bits) _)
    have sizeAt : answers.length ≤ replySize.eval bits.length := replyBound bits
    have prepared : initList (base core.base B input output postInput) bits =
        initList (base core.base B input output postInput) (bits.map (Equiv.refl Bool).symm) := by simp
    obtain ⟨steps, spent, ran⟩ := runAll
    have total : steps ≤
        (oracleTime + post.time.comp (X + replySize) + C 4 * X + C 2 * replySize + C 11).eval bits.length := by
      simp only [eval_add, eval_comp, eval_X, eval_mul, eval_C]
      omega
    have evaluation : Traces input output postInput post.outputAlphabet oracle
        (initList (base core.base B input output postInput) bits) (haltWith postEnd) _ (queries bits) :=
      ⟨steps, total, by simpa only [List.nil_append, List.append_nil] using ran⟩
    exact prepared ▸ evaluation
  · have reads : (haltWith postEnd).stk (.inr (.inr B.k₁)) = finalBits :=
      (StackPhaseLink.place_here _ (post_inj (A := core) (B := B)) prepended.stk (haltList B finalBits).stk B.k₁).trans
        (BitMachineCompose.halt_at B finalBits)
    change ((haltWith postEnd).stk (.inr (.inr B.k₁))).map post.outputAlphabet = _
    rw [reads]
    simp [finalBits, answers, List.map_map, Function.comp_def]

open Polynomial in
theorem polynomial_append_input {f g : List Bool → List Bool}
    (core : BitOracleTime.Machine) (language : List Bool → Prop)
    (oracleTime replySize : Polynomial Nat)
    (oracleRun : BitOracleTime.ComputesIn core language oracleTime f)
    (replyBound : ∀ bits, (f bits).length ≤ replySize.eval bits.length)
    (input : core.base.Γ core.base.k₀ = Bool) (output : core.base.Γ core.base.k₁ = Bool)
    (inputEq : core.inputAlphabet = Equiv.cast input) (outputEq : core.outputAlphabet = Equiv.cast output)
    (post : TM2ComputableInPolyTime id id g) (postInput : post.tm.Γ post.tm.k₀ = Bool)
    (postInputEq : post.inputAlphabet = Equiv.cast postInput) :
    BitOracleTime.ComputesIn (machine core post.tm input output postInput post.outputAlphabet) language
      (oracleTime + post.time.comp (X + replySize) + C 4 * X + C 2 * replySize + C 11)
      (fun bits => g (bits ++ f bits)) := by
  obtain ⟨_, run⟩ := oracleRun.exists_trace
  exact (polynomial_append_input_trace core (BitOracleTime.characteristic language) oracleTime replySize run
    replyBound input output inputEq outputEq post postInput postInputEq).to_computesIn

end NPOracle.BitOracleAppendInput
