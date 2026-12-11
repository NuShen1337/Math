import Theoretical.Rank.RankInstanceTMModel

namespace NPOracle.RankRowTM

open Turing

inductive Stack where
  | fields | seen | unread | prior | priorScratch | reverseCode
  | evaluator (stack : CircuitEvalTM.Stack)
  deriving DecidableEq, Fintype

inductive Label where
  | field | collect | reverseCode | copyPrefix | restorePrefix
  | evaluate (label : CircuitEvalTM.Label)
  | afterEval
  | clearWires (last : Bool)
  | restoreWord | restoreFields
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .fields | .seen => RankInstanceTM.Token
  | .reverseCode => CircuitEvalTM.Token
  | .evaluator k => CircuitEvalTM.Alphabet k
  | _ => Bool

structure Register where
  evaluator : CircuitEvalTM.Register := CircuitEvalTM.clear
  fieldToken : Option RankInstanceTM.Token := none
  command : Option CircuitEvalTM.Token := none
  bit : Option Bool := none
  result : Option Bool := none
  legal : Bool := true
  output : Option Bool := none

instance : Fintype Register :=
  Fintype.ofEquiv
    (CircuitEvalTM.Register × Option RankInstanceTM.Token × Option CircuitEvalTM.Token ×
      Option Bool × Option Bool × Bool × Option Bool)
    { toFun := fun (e, t, c, b, r, legal, output) => ⟨e, t, c, b, r, legal, output⟩
      invFun := fun r => (r.evaluator, r.fieldToken, r.command, r.bit, r.result, r.legal, r.output)
      left_inv := by rintro ⟨e, t, c, b, r, legal, output⟩; rfl
      right_inv := by intro r; cases r; rfl }

def status (legal : Bool) (output : Option Bool := none) : Register :=
  { legal := legal, output := output }

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun r => status r.legal r.output) (.goto fun _ => l)

def reject : Code := .load (fun _ => status false) .halt

def fieldInstruction (t : Option RankInstanceTM.Token) : Option CircuitEvalTM.Token :=
  match t with
  | some (.instruction c) => some c
  | _ => none

def liftEvaluator : CircuitEvalTM.Code → Code
  | .push k f q => .push (.evaluator k) (fun r => f r.evaluator) (liftEvaluator q)
  | .peek k f q => .peek (.evaluator k) (fun r v => { r with evaluator := f r.evaluator v }) (liftEvaluator q)
  | .pop k f q => .pop (.evaluator k) (fun r v => { r with evaluator := f r.evaluator v }) (liftEvaluator q)
  | .load f q => .load (fun r => { r with evaluator := f r.evaluator }) (liftEvaluator q)
  | .branch f p q => .branch (fun r => f r.evaluator) (liftEvaluator p) (liftEvaluator q)
  | .goto f => .goto fun r => .evaluate (f r.evaluator)
  | .halt => .goto fun _ => .afterEval

/-- Each local circuit receives the prefix preceding its answer bit.
The final circuit receives the whole word. Field tokens and word bits are
restored for the caller before returning the two verdicts. -/
def instructions : Label → Code
  | .field =>
    .pop .fields (fun r t => { r with fieldToken := t })
      (.branch (fun r => r.fieldToken == some .boundary)
        (.push .seen (fun _ => .boundary) (jump .collect)) reject)
  | .collect =>
    .peek .fields (fun r t => { r with command := fieldInstruction t })
      (.branch (fun r => r.command.isSome)
        (.pop .fields (fun r _ => r)
          (.push .seen (fun r => .instruction (r.command.getD .zero))
            (.push .reverseCode (fun r => r.command.getD .zero) (jump .collect))))
        (jump .reverseCode))
  | .reverseCode =>
    .pop .reverseCode (fun r t => { r with command := t })
      (.branch (fun r => r.command.isSome)
        (.push (.evaluator .program) (fun r => r.command.getD .zero) (jump .reverseCode))
        (jump .copyPrefix))
  | .copyPrefix =>
    .pop .prior (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .priorScratch (fun r => r.bit.getD false) (jump .copyPrefix))
        (jump .restorePrefix))
  | .restorePrefix =>
    .pop .priorScratch (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .prior (fun r => r.bit.getD false)
          (.push (.evaluator .wires) (fun r => r.bit.getD false) (jump .restorePrefix)))
        (jump (.evaluate .dispatch)))
  | .evaluate l => liftEvaluator (CircuitEvalTM.instructions l)
  | .afterEval =>
    .pop (.evaluator .results) (fun r b => { r with result := b })
      (.branch (fun r => r.result.isSome)
        (.pop .unread (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome)
            (.push .prior (fun r => r.bit.getD false)
              (.load (fun r => { r with legal := r.legal && (!r.bit.getD false || r.result.getD false) })
                (jump (.clearWires false))))
            (.load (fun r => { r with output := r.result }) (jump (.clearWires true)))))
        reject)
  | .clearWires last =>
    .pop (.evaluator .wires) (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (jump (.clearWires last))
        (jump (if last then .restoreWord else .field)))
  | .restoreWord =>
    .pop .prior (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .unread (fun r => r.bit.getD false) (jump .restoreWord))
        (jump .restoreFields))
  | .restoreFields =>
    .pop .seen (fun r t => { r with fieldToken := t })
      (.branch (fun r => r.fieldToken.isSome)
        (.push .fields (fun r => r.fieldToken.getD .boundary) (jump .restoreFields))
        (.load (fun r => status r.legal r.output) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .fields
  k₁ := .unread
  Γ := Alphabet
  Λ := Label
  main := .field
  σ := Register
  initialState := status true
  Γk₀Fin := inferInstanceAs (Fintype RankInstanceTM.Token)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  fields : List RankInstanceTM.Token := []
  seen : List RankInstanceTM.Token := []
  unread : List Bool := []
  prior : List Bool := []
  priorScratch : List Bool := []
  reverseCode : List CircuitEvalTM.Token := []

def stores (s : Stacks) (eval : (k : CircuitEvalTM.Stack) → List (CircuitEvalTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .fields => s.fields
  | .seen => s.seen
  | .unread => s.unread
  | .prior => s.prior
  | .priorScratch => s.priorScratch
  | .reverseCode => s.reverseCode
  | .evaluator k => eval k

def config (l : Option Label) (r : Register) (s : Stacks)
    (eval : (k : CircuitEvalTM.Stack) → List (CircuitEvalTM.Alphabet k)) :
    TM2.Cfg Alphabet Label Register :=
  ⟨l, r, stores s eval⟩

def withEval (l : Label) (legal : Bool) (output : Option Bool) (s : Stacks)
    (program : List CircuitEvalTM.Token := []) (wires results : List Bool := []) : Cfg :=
  config (some l) (status legal output) s (CircuitEvalTM.config none CircuitEvalTM.clear program wires results []).stk

def start (program : List RankInstanceTM.Token) (word : List Bool) : Cfg :=
  withEval .field true none { fields := program, unread := word }

def final (program : List RankInstanceTM.Token) (word : List Bool) (legal output : Bool) : Cfg :=
  config none (status legal (some output)) { fields := program, unread := word } (fun _ => [])

def outputStart (field : List RankInstanceTM.Token) (reversedWord : List Bool) : Cfg :=
  withEval .field true none { fields := field, prior := reversedWord }

def fieldTime {n : Nat} (C : BooleanCircuit n) : Nat :=
  2 * (CircuitEvalTM.circuitCode C).length + 3 * n + C.gateCount + CircuitEvalTM.circuitTime C + 7

def outputTime {n : Nat} (C : BooleanCircuit n) : Nat :=
  fieldTime C + (n + 1) + ((RankInstanceTM.fieldCode C).length + 1)

def timeBound (I : ActualRankEncoding.Instance) : Nat :=
  ((List.finRange I.queries).map (fun i => fieldTime (I.localCircuit i))).sum +
    fieldTime I.outputCircuit + (I.queries + 1) + ((RankInstanceTM.instanceCode I).length + 1)

end NPOracle.RankRowTM
