import Theoretical.Hierarchy.Field.ResidueQueryRuntimeModel
import Theoretical.Machines.Core.HistoryProgramTM
import Theoretical.Hierarchy.Field.ResidueQueryMachine

namespace NPOracle.ResidueQueryRuntime

open Turing StateTransition StackPhaseLink BinaryResidue

set_option backward.isDefEq.respectTransparency false

private abbrev PrepareTapes := ∀ k, List (HistoryProgramTM.Alphabet k)
private abbrev GenerateTapes := ∀ k, List (ResidueQueryMachine.Alphabet k)

private def prepareLayout (query : List QueryTemplateTM.Piece) (tapes : PrepareTapes) : ∀ s : Stack, List (Alphabet s)
  | .prepare k => tapes k
  | .generate (.fill .template) => query
  | .generate _ => []

private def generateLayout (bits : List Bool) (tapes : GenerateTapes) : ∀ s : Stack, List (Alphabet s)
  | .prepare .history => bits
  | .prepare .output => tapes (.evaluate .program)
  | .prepare _ => []
  | .generate (.evaluate .program) => []
  | .generate k => tapes k

private theorem generate_slot_injective : Function.Injective generatePhase.slot := by
  intro a b he
  cases a with
  | evaluate a =>
    cases b with
    | evaluate b => cases a <;> cases b <;> cases he <;> rfl
    | fill b => cases a <;> cases he
  | fill a =>
    cases b with
    | evaluate b => cases b <;> cases he
    | fill b => cases he; rfl

private theorem prepare_place (query : List QueryTemplateTM.Piece) (tapes : PrepareTapes) :
    place preparePhase (buffers [] [] query []) tapes = prepareLayout query tapes := by
  apply place_agrees preparePhase (fun _ _ h => Stack.prepare.inj h)
  · intro k
    rfl
  · intro s hn
    cases s with
    | prepare k => exact (hn ⟨k, rfl⟩).elim
    | generate k => cases k with | evaluate k => cases k <;> rfl | fill k => cases k <;> rfl

private theorem generate_place (bits : List Bool) (tapes : GenerateTapes) :
    place generatePhase (buffers [] bits [] []) tapes = generateLayout bits tapes := by
  apply place_agrees generatePhase generate_slot_injective
  · intro k
    cases k with | evaluate k => cases k <;> rfl | fill k => cases k <;> rfl
  · intro s hn
    cases s with
    | prepare k =>
      cases k with
      | output => exact (hn ⟨.evaluate .program, rfl⟩).elim
      | _ => rfl
    | generate k =>
      cases k with
      | fill k => exact (hn ⟨.fill k, rfl⟩).elim
      | evaluate k =>
        cases k with
        | program => rfl
        | wires => exact (hn ⟨.evaluate .wires, rfl⟩).elim
        | results => exact (hn ⟨.evaluate .results, rfl⟩).elim
        | displaced => exact (hn ⟨.evaluate .displaced, rfl⟩).elim

private theorem init_image (pattern : List HistoryProgramTM.Piece) (bits : List Bool) (query : List QueryTemplateTM.Piece) :
    image preparePhase (buffers [] [] query []) (HistoryProgramTM.start pattern bits) = start pattern bits query := by
  unfold image start
  rw [prepare_place]
  congr
  funext s
  cases s with
  | prepare k => cases k <;> rfl
  | generate k => cases k with | evaluate k => cases k <;> rfl | fill k => cases k <;> rfl

private theorem handoff_step (bits : List Bool) (query : List QueryTemplateTM.Piece) (program : List CircuitEvalTM.Token) :
    machine.step (image preparePhase (buffers [] [] query []) (HistoryProgramTM.final bits program)) =
      some (image generatePhase (buffers [] bits [] []) (ResidueQueryMachine.start program query)) := by
  change TM2.step instructions _ = _
  unfold image
  rw [prepare_place, generate_place]
  let reg := Register.generate (.evaluate CircuitEvalTM.clear)
  let label := some (Label.generate (.evaluate .dispatch))
  change some (⟨label, reg, prepareLayout query (HistoryProgramTM.final bits program).stk⟩ : Cfg) =
    some ⟨label, reg, generateLayout bits (ResidueQueryMachine.start program query).stk⟩
  congr
  funext s
  cases s with
  | prepare k => cases k <;> rfl
  | generate k => cases k with | evaluate k => cases k <;> rfl | fill k => cases k <;> rfl

private theorem finish_step (bits word : List Bool) :
    machine.step (image generatePhase (buffers [] bits [] []) (ResidueQueryMachine.final word)) = some (final bits word) := by
  change TM2.step instructions _ = _
  unfold image final
  rw [generate_place]
  let reg := Register.generate (.fill { valid := true })
  change some (⟨none, reg, generateLayout bits (ResidueQueryMachine.final word).stk⟩ : Cfg) =
    some ⟨none, reg, buffers [] bits [] word⟩
  congr
  funext s
  cases s with
  | prepare k => cases k <;> rfl
  | generate k => cases k with | evaluate k => cases k <;> rfl | fill k => cases k <;> rfl

private abbrev RunsIn (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem step_run {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem then_run {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (k : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) h k⟩

/-- From one packed history tape and the static templates, this finite
TM₂ constructs the invocation stream, computes dynamic comparison bits,
and emits the actual serialized query. Both handoffs use shared stacks. -/
theorem produce_query_from_history {h : Nat} (free : Nat) (modulus : Coefficients h) (coordinate : Fin h)
    (cs : List LocalArithmetization.Constraint) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate free modulus coordinate cs history.length
    let bits := List.ofFn (historyBits history)
    let program := historyProgramPattern history.length slots
    let word := ActualRankEncoding.encodeCircuit (compileResidue free modulus coordinate cs history)
    RunsIn (start program bits (slots.map slotStatus)) (final bits word) (clock h history.length program bits word) := by
  dsimp only
  let slots := residueQueryTemplate free modulus coordinate cs history.length
  let bits := List.ofFn (historyBits history)
  let pattern := historyProgramPattern history.length slots
  let query := slots.map slotStatus
  let invocations := (historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code
  let word := ActualRankEncoding.encodeCircuit (compileResidue free modulus coordinate cs history)
  have hp := embed_run preparePhase (fun _ _ he => Stack.prepare.inj he) (fun _ => rfl) (buffers [] [] query [])
    HistoryProgramTM.instructions instructions (fun _ => rfl) (prepare_history_program_tm_clock history slots)
  have hp' : RunsIn (start pattern bits query)
      (image preparePhase (buffers [] [] query []) (HistoryProgramTM.final bits invocations))
      (HistoryProgramTM.clock pattern bits) := by
    rw [init_image] at hp
    exact hp
  have hg := embed_run generatePhase generate_slot_injective (fun _ => rfl) (buffers [] bits [] [])
    ResidueQueryMachine.instructions instructions (fun _ => rfl)
    (ResidueQueryMachine.produce_residue_query free modulus coordinate cs history)
  have h := then_run (then_run hp' (step_run (handoff_step bits query invocations))) hg
  exact then_run h (step_run (finish_step bits word))

end NPOracle.ResidueQueryRuntime
