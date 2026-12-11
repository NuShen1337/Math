import Theoretical.Rank.RankHeaderTMModel
import Theoretical.Machines.Circuits.FormulaCompilerTMModel

namespace NPOracle.RankInstanceTM

open Turing

inductive Token where
  | boundary
  | instruction (token : CircuitEvalTM.Token)
  deriving DecidableEq, Fintype

inductive Stack where
  | header (stack : RankHeaderTM.Stack)
  | compiler (stack : FormulaCompilerTM.Stack)
  | arity | collected | output
  deriving DecidableEq, Fintype

inductive Label where
  | header (label : RankHeaderTM.Label)
  | afterHeader | nextCircuit
  | copyArity (last : Bool)
  | restoreArity (last : Bool)
  | compile (last : Bool) (label : FormulaCompilerTM.Label)
  | afterCircuit (last : Bool)
  | saveProgram (last : Bool)
  | clearWidth (last : Bool)
  | reverseOutput
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .header k => RankHeaderTM.Alphabet k
  | .compiler k => FormulaCompilerTM.Alphabet k
  | .arity => Unit
  | .collected | .output => Token

structure Register where
  header : RankHeaderTM.Register
  compiler : FormulaCompilerTM.Register
  instruction : Option CircuitEvalTM.Token := none
  token : Option Token := none
  present : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := ⟨RankHeaderTM.clear, FormulaCompilerTM.clear, none, none, false, false⟩

abbrev Code := TM2.Stmt Alphabet Label Register

def headerStack : RankHeaderTM.Stack → Stack
  | .source => .compiler .source
  | k => .header k

theorem headerAlphabet (k : RankHeaderTM.Stack) :
    RankHeaderTM.Alphabet k = Alphabet (headerStack k) := by cases k <;> rfl

def liftHeader : RankHeaderTM.Code → Code
  | .push k f q => .push (headerStack k) (fun r => cast (headerAlphabet k) (f r.header)) (liftHeader q)
  | .peek k f q => .peek (headerStack k)
      (fun r v => { r with header := f r.header (v.map (cast (headerAlphabet k).symm)) }) (liftHeader q)
  | .pop k f q => .pop (headerStack k)
      (fun r v => { r with header := f r.header (v.map (cast (headerAlphabet k).symm)) }) (liftHeader q)
  | .load f q => .load (fun r => { r with header := f r.header }) (liftHeader q)
  | .branch f p q => .branch (fun r => f r.header) (liftHeader p) (liftHeader q)
  | .goto f => .goto fun r => .header (f r.header)
  | .halt => .goto fun _ => .afterHeader

def liftCompiler (last : Bool) : FormulaCompilerTM.Code → Code
  | .push k f q => .push (.compiler k) (fun r => f r.compiler) (liftCompiler last q)
  | .peek k f q => .peek (.compiler k) (fun r v => { r with compiler := f r.compiler v }) (liftCompiler last q)
  | .pop k f q => .pop (.compiler k) (fun r v => { r with compiler := f r.compiler v }) (liftCompiler last q)
  | .load f q => .load (fun r => { r with compiler := f r.compiler }) (liftCompiler last q)
  | .branch f p q => .branch (fun r => f r.compiler) (liftCompiler last p) (liftCompiler last q)
  | .goto f => .goto fun r => .compile last (f r.compiler)
  | .halt => .goto fun _ => .afterCircuit last

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def popUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun r u => { r with present := u.isSome }) (.branch (fun r => r.present) yes no)

/-- The unread source is shared. After each local circuit, one additional
input wire becomes available to the next circuit. The last circuit uses all
query wires. Each program is delimited in the output tape. -/
def instructions : Label → Code
  | .header l => liftHeader (RankHeaderTM.instructions l)
  | .afterHeader => .branch (fun r => r.header.accepted) (jump .nextCircuit) (.load (fun _ => clear) .halt)
  | .nextCircuit => popUnit (.header .width) (jump (.copyArity false)) (jump (.copyArity true))
  | .copyArity last =>
    popUnit .arity
      (.push (.header .scratch) (fun _ => ()) (.push (.compiler .width) (fun _ => ()) (jump (.copyArity last))))
      (jump (.restoreArity last))
  | .restoreArity last =>
    popUnit (.header .scratch) (.push .arity (fun _ => ()) (jump (.restoreArity last)))
      (.push (.compiler .pending) (fun _ => .finishCircuit)
        (.push (.compiler .pending) (fun _ => .readOutput) (jump (.compile last .countGates))))
  | .compile last l => liftCompiler last (FormulaCompilerTM.instructions l)
  | .afterCircuit last =>
    .branch (fun r => r.compiler.accepted) (.push .collected (fun _ => .boundary) (jump (.saveProgram last)))
      (.load (fun _ => clear) .halt)
  | .saveProgram last =>
    .pop (.compiler .program) (fun r v => { r with instruction := v })
      (.branch (fun r => r.instruction.isSome)
        (.push .collected (fun r => .instruction (r.instruction.getD .zero)) (jump (.saveProgram last)))
        (jump (.clearWidth last)))
  | .clearWidth last =>
    popUnit (.compiler .width) (jump (.clearWidth last))
      (if last then jump .reverseOutput else .push .arity (fun _ => ()) (jump .nextCircuit))
  | .reverseOutput =>
    .pop .collected (fun r v => { r with token := v })
      (.branch (fun r => r.token.isSome)
        (.push .output (fun r => r.token.getD .boundary) (jump .reverseOutput))
        (.load (fun _ => { clear with accepted := true }) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .compiler .source
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .header .queries
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

def fieldCode {n : Nat} (C : BooleanCircuit n) : List Token :=
  .boundary :: (CircuitEvalTM.circuitCode C).map .instruction

def instanceCode (I : ActualRankEncoding.Instance) : List Token :=
  (List.finRange I.queries).flatMap (fun i => fieldCode (I.localCircuit i)) ++ fieldCode I.outputCircuit

def final (I : ActualRankEncoding.Instance) (signs thresholdBits : List Bool) : Cfg :=
  ⟨none, { clear with accepted := true }, fun k => match k with
    | .compiler .source => thresholdBits
    | .header .signs => signs
    | .arity => List.replicate I.queries ()
    | .output => instanceCode I
    | _ => []⟩

def fieldTime {n : Nat} (C : BooleanCircuit n) : Nat :=
  (2 * n + 3) + FormulaCompilerTM.circuitCompileBudget n (ActualRankEncoding.encodeCircuit C).length + 1 +
    ((CircuitEvalTM.circuitCode C).length + 1) + (n + C.gateCount + 1)

def instanceTime (I : ActualRankEncoding.Instance) : Nat :=
  (RankHeaderTM.headerTime I.queries + 1) +
    ((List.finRange I.queries).map (fun i => fieldTime (I.localCircuit i))).sum +
    fieldTime I.outputCircuit + ((instanceCode I).length + 1)

end NPOracle.RankInstanceTM
