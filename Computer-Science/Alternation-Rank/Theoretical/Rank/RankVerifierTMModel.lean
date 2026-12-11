import Theoretical.Rank.RankWitnessLengthTMModel
import Theoretical.Rank.RankRowsTMModel
import Theoretical.Rank.RankPairsTMModel
import Theoretical.Rank.RankSignInstanceTMModel
import Theoretical.Rank.GlobalRankExpandTMModel

namespace NPOracle.RankVerifierTM

open Turing

inductive Stack where
  | witness | source | width | scratchWidth | reversedInput | signs | program | answer
  | compiler (s : RankInstanceTM.Stack) | guard (s : RankWitnessLengthTM.Stack)
  | rows (s : RankRowsTM.Stack) | pairs (s : RankPairsTM.Stack) | signCheck (s : RankSignInstanceTM.Stack)
  | expand (s : GlobalRankExpandTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .witness | .source | .reversedInput | .signs | .answer => Bool
  | .width | .scratchWidth => Unit
  | .program => RankInstanceTM.Token
  | .compiler s => RankInstanceTM.Alphabet s
  | .guard s => RankWitnessLengthTM.Alphabet s
  | .rows s => RankRowsTM.Alphabet s
  | .pairs s => RankPairsTM.Alphabet s
  | .signCheck s => RankSignInstanceTM.Alphabet s
  | .expand s => GlobalRankExpandTM.Alphabet s

inductive InputPass where
  | toScratch | toSource | toWitness
  deriving DecidableEq

instance : Fintype InputPass := Fintype.ofList [.toScratch, .toSource, .toWitness] (by intro p; cases p <;> simp)

inductive Label where
  | reversePacked (pass : InputPass) | reverseGlobalPacked (pass : InputPass)
  | readSize | copyInput | restoreInput | copyWidth | restoreWidth
  | readGlobalSize | copyGlobalInput | restoreGlobalInput
  | expand (l : GlobalRankExpandTM.Label) | afterExpand | clearExpand
  | compiler (l : RankInstanceTM.Label) | afterCompiler
  | guard (l : RankWitnessLengthTM.Label) | afterGuard
  | rows (l : RankRowsTM.Label) | afterRows
  | pairs (l : RankPairsTM.Label) | afterPairs
  | signCheck (l : RankSignInstanceTM.Label) | afterSignCheck
  deriving DecidableEq, Fintype

inductive Register where
  | bit (value : Option Bool)
  | compiler (r : RankInstanceTM.Register)
  | guard (r : RankWitnessLengthTM.Register)
  | rows (r : RankRowsTM.Register)
  | pairs (r : RankPairsTM.Register)
  | signCheck (r : RankSignInstanceTM.Register)
  | expand (r : GlobalRankExpandTM.Register)
  | result (accept : Bool)
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (s : Stack) → List (Alphabet s)

structure Phase {K : Type} (Γ : K → Type) (Λ σ : Type) where
  slot : K → Stack
  alphabet : ∀ k, Γ k = Alphabet (slot k)
  load : Register → σ
  save : σ → Register
  label : Λ → Label
  stop : Label

def lift {K Λ σ : Type} {Γ : K → Type} (p : Phase Γ Λ σ) : TM2.Stmt Γ Λ σ → Code
  | .push k f q => .push (p.slot k) (fun r => cast (p.alphabet k) (f (p.load r))) (lift p q)
  | .peek k f q => .peek (p.slot k)
      (fun r b => p.save (f (p.load r) (b.map (cast (p.alphabet k).symm)))) (lift p q)
  | .pop k f q => .pop (p.slot k)
      (fun r b => p.save (f (p.load r) (b.map (cast (p.alphabet k).symm)))) (lift p q)
  | .load f q => .load (fun r => p.save (f (p.load r))) (lift p q)
  | .branch f yes no => .branch (fun r => f (p.load r)) (lift p yes) (lift p no)
  | .goto f => .goto fun r => p.label (f (p.load r))
  | .halt => .goto fun _ => p.stop

def compilerSlot : RankInstanceTM.Stack → Stack
  | .compiler .source => .source
  | .header .signs => .signs
  | .arity => .width
  | .output => .program
  | k => .compiler k

def guardSlot : RankWitnessLengthTM.Stack → Stack
  | .threshold => .source
  | .witness => .witness
  | k => .guard k

def rowsSlot : RankRowsTM.Stack → Stack
  | .witness => .witness
  | .width => .width
  | .row .fields => .program
  | k => .rows k

def pairsSlot : RankPairsTM.Stack → Stack
  | .width => .width
  | .signs => .signs
  | .witness => .witness
  | k => .pairs k

def signsSlot : RankSignInstanceTM.Stack → Stack
  | .rows => .width
  | .program => .program
  | .row .negative => .signs
  | k => .signCheck k

def expandSlot : GlobalRankExpandTM.Stack → Stack
  | .header .source => .source
  | k => .expand k

def expandPhase : Phase GlobalRankExpandTM.Alphabet GlobalRankExpandTM.Label GlobalRankExpandTM.Register where
  slot := expandSlot
  alphabet k := by cases k with | header k => cases k <;> rfl | _ => rfl
  load r := match r with | .expand v => v | _ => GlobalRankExpandTM.clear
  save := .expand
  label := .expand
  stop := .afterExpand

def compilerPhase : Phase RankInstanceTM.Alphabet RankInstanceTM.Label RankInstanceTM.Register where
  slot := compilerSlot
  alphabet k := by cases k with
    | header k => cases k <;> rfl
    | compiler k => cases k <;> rfl
    | _ => rfl
  load r := match r with | .compiler v => v | _ => RankInstanceTM.clear
  save := .compiler
  label := .compiler
  stop := .afterCompiler

def guardPhase : Phase RankWitnessLengthTM.Alphabet RankWitnessLengthTM.Label RankWitnessLengthTM.Register where
  slot := guardSlot
  alphabet k := by cases k <;> rfl
  load r := match r with | .guard v => v | _ => RankWitnessLengthTM.clear
  save := .guard
  label := .guard
  stop := .afterGuard

def rowsPhase : Phase RankRowsTM.Alphabet RankRowsTM.Label RankRowsTM.Register where
  slot := rowsSlot
  alphabet k := by cases k with | row k => cases k <;> rfl | _ => rfl
  load r := match r with | .rows v => v | _ => RankRowsTM.status RankRowsTM.initial
  save := .rows
  label := .rows
  stop := .afterRows

def pairsPhase : Phase RankPairsTM.Alphabet RankPairsTM.Label RankPairsTM.Register where
  slot := pairsSlot
  alphabet k := by cases k <;> rfl
  load r := match r with | .pairs v => v | _ => RankPairsTM.status true
  save := .pairs
  label := .pairs
  stop := .afterPairs

def signsPhase : Phase RankSignInstanceTM.Alphabet RankSignInstanceTM.Label RankSignInstanceTM.Register where
  slot := signsSlot
  alphabet k := by cases k with
    | row k => cases k <;> rfl
    | _ => rfl
  load r := match r with | .signCheck v => v | _ => RankSignInstanceTM.status true
  save := .signCheck
  label := .signCheck
  stop := .afterSignCheck

def getBit : Register → Option Bool
  | .bit b => b
  | _ => none

def jump (l : Label) (r : Register := .bit none) : Code := .load (fun _ => r) (.goto fun _ => l)

def finish (accept : Bool) : Code := .push .answer (fun _ => accept) (.load (fun _ => .result accept) .halt)

def popCount (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ x => .bit (some x.isSome)) (.branch (fun r => (getBit r).getD false) yes no)

def readBit (k : Stack) (f : Alphabet k → Bool) (next : Code) : Code :=
  .pop k (fun _ x => .bit (x.map f)) next

def movePacked (src dst : Stack) (read : Alphabet src → Bool) (write : Bool → Alphabet dst) (loop : Label)
    (next : Label) : Code :=
  readBit src read (.branch (fun r => (getBit r).isSome)
    (.push dst (fun r => write ((getBit r).getD false)) (jump loop)) (jump next))

def readSizeCode (loop next : Label) : Code :=
  readBit .witness id
    (.branch (fun r => getBit r == some true) (.push .scratchWidth (fun _ => ()) (jump loop))
      (.branch (fun r => (getBit r).isSome) (jump next) (finish false)))

def copyInputCode (loop next : Label) : Code :=
  popCount .scratchWidth
    (readBit .witness id (.branch (fun r => (getBit r).isSome)
      (.push .reversedInput (fun r => (getBit r).getD false) (jump loop)) (finish false)))
    (jump next)

def restoreInputCode (loop : Label) (next : Code) : Code :=
  readBit .reversedInput id
    (.branch (fun r => (getBit r).isSome) (.push .source (fun r => (getBit r).getD false) (jump loop)) next)

def enterCompiler : Code := jump (.compiler (.header .queries)) (.compiler RankInstanceTM.clear)

/-- Decode a pair, compile the instance, and pass the original witness and
signs between the verified stages on shared stacks. -/
def instructions : Label → Code
  | .reversePacked .toScratch => movePacked .witness .reversedInput id id (.reversePacked .toScratch) (.reversePacked .toSource)
  | .reversePacked .toSource => movePacked .reversedInput .source id id (.reversePacked .toSource) (.reversePacked .toWitness)
  | .reversePacked .toWitness => movePacked .source .witness id id (.reversePacked .toWitness) .readSize
  | .reverseGlobalPacked .toScratch =>
      movePacked .witness .reversedInput id id (.reverseGlobalPacked .toScratch) (.reverseGlobalPacked .toSource)
  | .reverseGlobalPacked .toSource =>
      movePacked .reversedInput .source id id (.reverseGlobalPacked .toSource) (.reverseGlobalPacked .toWitness)
  | .reverseGlobalPacked .toWitness => movePacked .source .witness id id (.reverseGlobalPacked .toWitness) .readGlobalSize
  | .readSize => readSizeCode .readSize .copyInput
  | .copyInput => copyInputCode .copyInput .restoreInput
  | .restoreInput => restoreInputCode .restoreInput enterCompiler
  | .readGlobalSize => readSizeCode .readGlobalSize .copyGlobalInput
  | .copyGlobalInput => copyInputCode .copyGlobalInput .restoreGlobalInput
  | .restoreGlobalInput => restoreInputCode .restoreGlobalInput
      (jump (.expand (.header .queries)) (.expand GlobalRankExpandTM.clear))
  | .expand l => lift expandPhase (GlobalRankExpandTM.instructions l)
  | .afterExpand => .branch (fun r => (expandPhase.load r).accepted) (jump .clearExpand) (finish false)
  | .clearExpand => popCount (.expand .arity) (jump .clearExpand) enterCompiler
  | .compiler l => lift compilerPhase (RankInstanceTM.instructions l)
  | .afterCompiler => .branch (fun r => (compilerPhase.load r).accepted) (jump .copyWidth) (finish false)
  | .copyWidth => popCount .width
      (.push .scratchWidth (fun _ => ()) (.push (.guard .width) (fun _ => ()) (jump .copyWidth)))
      (jump .restoreWidth)
  | .restoreWidth => popCount .scratchWidth (.push .width (fun _ => ()) (jump .restoreWidth))
      (jump (.guard .stripZeros) (.guard RankWitnessLengthTM.clear))
  | .guard l => lift guardPhase (RankWitnessLengthTM.instructions l)
  | .afterGuard => .branch (fun r => (guardPhase.load r).accepted)
      (jump (.rows .next) (.rows (RankRowsTM.status RankRowsTM.initial))) (finish false)
  | .rows l => lift rowsPhase (RankRowsTM.instructions l)
  | .afterRows => .branch (fun r => (rowsPhase.load r).verdict.okay)
      (jump (.pairs .outer) (.pairs (RankPairsTM.status true))) (finish false)
  | .pairs l => lift pairsPhase (RankPairsTM.instructions l)
  | .afterPairs => .branch (fun r => (pairsPhase.load r).okay)
      (jump (.signCheck .copyWidth) (.signCheck (RankSignInstanceTM.status true))) (finish false)
  | .signCheck l => lift signsPhase (RankSignInstanceTM.instructions l)
  | .afterSignCheck => .branch (fun r => (signsPhase.load r).okay) (finish true) (finish false)

def machine : FinTM2 where
  K := Stack
  k₀ := .witness
  k₁ := .answer
  Γ := Alphabet
  Λ := Label
  main := .readSize
  σ := Register
  initialState := .bit none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def globalMachine : FinTM2 := { machine with main := .readGlobalSize }

def pack (input witness : List Bool) : List Bool := ThresholdEncoding.unary input.length ++ input ++ witness

/-- Executable initial configuration, without evaluating the bundled machine's
enumerations of all register values and stack alphabets. -/
def initialConfig (bits : List Bool) : Cfg := ⟨some .readSize, .bit none, fun k => match k with
  | .witness => bits
  | _ => []⟩

theorem initialConfig_eq (bits : List Bool) : initialConfig bits = initList machine bits := by
  unfold initialConfig initList
  congr 1
  funext k
  cases k <;> rfl

def globalInitialConfig (bits : List Bool) : Cfg := { initialConfig bits with l := some .readGlobalSize }

theorem globalInitialConfig_eq (bits : List Bool) : globalInitialConfig bits = initList globalMachine bits := by
  unfold globalInitialConfig initialConfig initList
  dsimp only [globalMachine, machine]
  congr 1
  funext k
  cases k <;> rfl

/-- The tape simulator reads the same packed word left to right. Its stack
representation initially presents the opposite order to the verifier. -/
def reverseInitialConfig (bits : List Bool) : Cfg :=
  { initialConfig bits.reverse with l := some (.reversePacked .toScratch) }

def reverseGlobalInitialConfig (bits : List Bool) : Cfg :=
  { initialConfig bits.reverse with l := some (.reverseGlobalPacked .toScratch) }

/-- Step the verifier without constructing the bundled finite-type enumerations. -/
def stepConfig (c : Cfg) : Option Cfg := TM2.step instructions c

theorem stepConfig_eq (c : Cfg) : stepConfig c = machine.step c := rfl

def accepted (c : Cfg) : Bool := match c.var with | .result b => b | _ => false

def verificationTime (inputLength witnessLength : Nat) : Nat :=
  80 * (inputLength + 1) ^ 3 + (2 * inputLength + 3) +
    RankWitnessLengthTM.timeBound inputLength inputLength witnessLength +
    2 ^ (7 * inputLength + 18) + 2 ^ (4 * inputLength + 7) + 2 ^ (10 * inputLength + 26) + 4

def timeBound (inputLength witnessLength : Nat) : Nat :=
  3 * inputLength + 3 + verificationTime inputLength witnessLength

def globalTimeBound (inputLength expandedLength witnessLength : Nat) : Nat :=
  3 * inputLength + 3 + GlobalRankExpandTM.timeBound inputLength + (inputLength + 2) +
    verificationTime expandedLength witnessLength

end NPOracle.RankVerifierTM
