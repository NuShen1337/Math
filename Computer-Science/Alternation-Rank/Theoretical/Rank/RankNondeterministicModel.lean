import Theoretical.Rank.RankVerifierTMModel

namespace NPOracle.RankNondeterministic

open Turing RankVerifierTM

inductive Label where
  | scan | guess | restore | writeSize | verify (label : RankVerifierTM.Label)
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def lift : RankVerifierTM.Code → Code
  | .push k f q => .push k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f yes no => .branch f (lift yes) (lift no)
  | .goto f => .goto fun r => .verify (f r)
  | .halt => .halt

def jump (next : Label) : Code := .load (fun _ => .bit none) (.goto fun _ => next)

def readBit (stack : Stack) (read : Alphabet stack → Bool) (yes no : Code) : Code :=
  .pop stack (fun _ b => .bit (b.map read)) (.branch (fun r => (getBit r).isSome) yes no)

def startLabel (global : Bool) : RankVerifierTM.Label :=
  if global then .readGlobalSize else .readSize

/-- At the guess label the three choices are to prepend a zero or a one to
the witness, or to finish guessing. All other labels are deterministic. -/
def instructions (global : Bool) (choice : Option Bool) : Label → Code
  | .scan =>
    readBit .source id
      (.push .reversedInput (fun r => (getBit r).getD false)
        (.push .scratchWidth (fun _ => ()) (jump .scan)))
      (jump .guess)
  | .guess => match choice with
    | none => jump .restore
    | some b => .push .witness (fun _ => b) (jump .guess)
  | .restore =>
    readBit .reversedInput id
      (.push .witness (fun r => (getBit r).getD false) (jump .restore))
      (.push .witness (fun _ => false) (jump .writeSize))
  | .writeSize =>
    readBit .scratchWidth (fun _ => true)
      (.push .witness (fun _ => true) (jump .writeSize))
      (jump (.verify (startLabel global)))
  | .verify l => lift (RankVerifierTM.instructions l)

def step (global : Bool) (choice : Option Bool) : Cfg → Option Cfg :=
  TM2.step (instructions global choice)

/-- An input starts on the source stack. No witness, length field or clock is
provided. -/
def initial (input : List Bool) : Cfg :=
  ⟨some .scan, .bit none, fun s => match s with
    | .source => input
    | _ => []⟩

inductive Run (global : Bool) : Cfg → Nat → Cfg → Prop where
  | refl (a : Cfg) : Run global a 0 a
  | head {a b c : Cfg} {time : Nat} (choice : Option Bool)
      (move : step global choice a = some b) (tail : Run global b time c) :
      Run global a (time + 1) c

def AcceptsWithin (global : Bool) (input : List Bool) (clock : Nat) : Prop :=
  ∃ c time, Run global (initial input) time c ∧ time ≤ clock ∧
    c.l = none ∧ RankVerifierTM.accepted ⟨none, c.var, c.stk⟩ = true

end NPOracle.RankNondeterministic
