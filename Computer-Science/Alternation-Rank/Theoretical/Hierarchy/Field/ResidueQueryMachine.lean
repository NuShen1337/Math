import Theoretical.Hierarchy.Field.ResidueQueryMachineModel
import Theoretical.Hierarchy.Field.ResidueHistoryCompareTM
import Theoretical.Machines.Core.QueryTemplateTM

namespace NPOracle.ResidueQueryMachine

open Turing StateTransition StackPhaseLink BinaryResidue

set_option backward.isDefEq.respectTransparency false

private abbrev EvalTapes := ∀ k, List (CircuitEvalTM.Alphabet k)
private abbrev FillTapes := ∀ k, List (QueryTemplateTM.Alphabet k)

private def evalLayout (pattern : List QueryTemplateTM.Piece) (tapes : EvalTapes) : ∀ s : Stack, List (Alphabet s)
  | .evaluate k => tapes k
  | .fill .template => pattern
  | .fill _ => []

private def fillLayout (tapes : FillTapes) : ∀ s : Stack, List (Alphabet s)
  | .evaluate .results => tapes .bits
  | .evaluate _ => []
  | .fill .bits => []
  | .fill k => tapes k

private theorem fill_slot_injective : Function.Injective fillPhase.slot := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem eval_place (pattern : List QueryTemplateTM.Piece) (tapes : EvalTapes) :
    place evalPhase (buffers [] [] pattern []) tapes = evalLayout pattern tapes := by
  apply place_agrees evalPhase (fun _ _ h => Stack.evaluate.inj h)
  · intro k
    rfl
  · intro s hn
    cases s with
    | evaluate k => exact (hn ⟨k, rfl⟩).elim
    | fill k => cases k <;> rfl

private theorem fill_place (tapes : FillTapes) : place fillPhase (buffers [] [] [] []) tapes = fillLayout tapes := by
  apply place_agrees fillPhase fill_slot_injective
  · intro k
    cases k <;> rfl
  · intro s hn
    cases s with
    | evaluate k =>
      cases k with
      | results => exact (hn ⟨.bits, rfl⟩).elim
      | _ => rfl
    | fill k =>
      cases k with
      | bits => rfl
      | template => exact (hn ⟨.template, rfl⟩).elim
      | reversed => exact (hn ⟨.reversed, rfl⟩).elim
      | output => exact (hn ⟨.output, rfl⟩).elim

private theorem eval_init (program : List CircuitEvalTM.Token) :
    initList CircuitEvalTM.machine program = CircuitEvalTM.ready program [] [] := by
  unfold initList CircuitEvalTM.ready CircuitEvalTM.config
  congr
  funext k
  cases k <;> rfl

private theorem eval_halt (flags : List Bool) :
    haltList CircuitEvalTM.machine flags = CircuitEvalTM.config none CircuitEvalTM.clear [] [] flags [] := by
  unfold haltList CircuitEvalTM.config
  congr
  funext k
  cases k <;> rfl

private theorem init_image (program : List CircuitEvalTM.Token) (pattern : List QueryTemplateTM.Piece) :
    image evalPhase (buffers [] [] pattern []) (initList CircuitEvalTM.machine program) = start program pattern := by
  rw [eval_init]
  unfold image start
  rw [eval_place]
  congr
  funext s
  cases s with
  | evaluate k => cases k <;> rfl
  | fill k => cases k <;> rfl

private theorem handoff_step (pattern : List QueryTemplateTM.Piece) (flags : List Bool) :
    machine.step (image evalPhase (buffers [] [] pattern []) (haltList CircuitEvalTM.machine flags)) =
      some (image fillPhase (buffers [] [] [] []) (QueryTemplateTM.start pattern flags)) := by
  change TM2.step instructions _ = _
  rw [eval_halt]
  unfold image
  rw [eval_place, fill_place]
  change some (⟨some (.fill .read), .fill {}, evalLayout pattern
    (CircuitEvalTM.config none CircuitEvalTM.clear [] [] flags []).stk⟩ : Cfg) =
      some ⟨some (.fill .read), .fill {}, fillLayout (QueryTemplateTM.start pattern flags).stk⟩
  congr
  funext s
  cases s with
  | evaluate k => cases k <;> rfl
  | fill k => cases k <;> rfl

private theorem finish_step (word : List Bool) :
    machine.step (image fillPhase (buffers [] [] [] []) (QueryTemplateTM.final word)) = some (final word) := by
  change TM2.step instructions _ = _
  unfold image final
  rw [fill_place]
  change some (⟨none, .fill { valid := true }, fillLayout (QueryTemplateTM.final word).stk⟩ : Cfg) =
    some ⟨none, .fill { valid := true }, buffers [] [] [] word⟩
  congr
  funext s
  cases s with
  | evaluate k => cases k <;> rfl
  | fill k => cases k <;> rfl

private abbrev RunsIn (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem step_run {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem then_run {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (k : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) h k⟩

/-- One finite TM₂ evaluates all historical comparisons and uses their
output on the shared flag tape to emit the query word. The input has a
prepared static template and prepared invocation encoding. -/
theorem run_query_machine {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) (word : List Bool)
    (hfill : QueryTemplateTM.fill (slots.map slotStatus) (slots.filterMap (slotComparison history)) = some word) :
    RunsIn (start ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code) (slots.map slotStatus))
      (final word) (queryMachineClock h history.length word) := by
  let pattern := slots.map slotStatus
  let flags := slots.filterMap (slotComparison history)
  have heval := history_comparisons_tm_clock history slots
  have hcomp := embed_run evalPhase (fun _ _ h => Stack.evaluate.inj h) (fun _ => rfl) (buffers [] [] pattern [])
    CircuitEvalTM.instructions instructions (fun _ => rfl) heval
  have hcomp' : RunsIn (start ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code) pattern)
      (image evalPhase (buffers [] [] pattern []) (haltList CircuitEvalTM.machine flags))
      (slots.length * historyCompareClock h history.length + 1) := by
    rw [init_image] at hcomp
    exact hcomp
  have hfillRun := embed_run fillPhase fill_slot_injective (fun _ => rfl) (buffers [] [] [] [])
    QueryTemplateTM.instructions instructions (fun _ => rfl) (QueryTemplateTM.run_fill pattern flags word hfill)
  have hlen : word.length = slots.length := by
    simpa only [pattern, List.length_map] using QueryTemplateTM.fill_length pattern flags word hfill
  have hlen' : pattern.length = word.length := by simp [pattern, hlen]
  have hcore := then_run (then_run hcomp' (step_run (handoff_step pattern flags)))
    (then_run hfillRun (step_run (finish_step word)))
  simpa only [queryMachineClock, ← hlen, hlen', Nat.add_assoc] using hcore

/-- The output of the composed machine is the actual encoded parity query
used by the residue checker. -/
theorem produce_residue_query {h : Nat} (free : Nat) (modulus : Coefficients h) (coordinate : Fin h)
    (cs : List LocalArithmetization.Constraint) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate free modulus coordinate cs history.length
    let word := ActualRankEncoding.encodeCircuit (compileResidue free modulus coordinate cs history)
    RunsIn (start ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code) (slots.map slotStatus))
      (final word) (queryMachineClock h history.length word) := by
  dsimp only
  exact run_query_machine history _ _ (fill_residue_query_template free modulus coordinate cs history)

end NPOracle.ResidueQueryMachine
