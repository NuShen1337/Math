import Theoretical.Machines.SAT.RawSATBatchModel

namespace NPOracle.SATFrameMergeTM

open Turing

inductive Stack where
  | input | remaining | length | reversed | count | output
  deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.input, .remaining, .length, .reversed, .count, .output] (by intro k; cases k <;> simp)

inductive Label where
  | frame | header | word | length | payload | restore | count
  deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofList [.frame, .header, .word, .length, .payload, .restore, .count] (by intro k; cases k <;> simp)

abbrev Alphabet := fun _ : Stack => Bool
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def jump (label : Label) : Code := .load (fun _ => none) (.goto fun _ => label)
def clearHalt : Code := .load (fun _ => none) .halt
def pop (s : Stack) (after : Code) : Code := .pop s (fun _ bit => bit) after
def pushBit (s : Stack) (after : Code) : Code := .push s (Option.getD · false) after

def instructions : Label → Code
  | .frame => .peek .input (fun _ bit => bit) (.branch Option.isSome (jump .header) (jump .restore))
  | .header => pop .input (.branch (· == some true) (.push .remaining (fun _ => true) (jump .header))
      (.branch Option.isSome (jump .word) clearHalt))
  | .word => pop .remaining (.branch Option.isSome (jump .length) (jump .frame))
  | .length => pop .input (.branch (· == some true)
      (.push .length (fun _ => true) (.push .reversed (fun _ => true) (jump .length)))
      (.branch Option.isSome (.push .reversed (fun _ => false) (.push .count (fun _ => true) (jump .payload))) clearHalt))
  | .payload => pop .length (.branch Option.isSome
      (pop .input (.branch Option.isSome (pushBit .reversed (jump .payload)) clearHalt))
      (jump .word))
  | .restore => pop .reversed (.branch Option.isSome (pushBit .output (jump .restore))
      (.push .output (fun _ => false) (jump .count)))
  | .count => pop .count (.branch Option.isSome (.push .output (fun _ => true) (jump .count)) clearHalt)

/-- Merge consecutive complete raw query frames in a single scan.
Only the combined count is written after the full payload has been read. -/
def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .frame
  σ := Option Bool
  initialState := none
  m := instructions

structure Tapes where
  input : List Bool := []
  remaining : List Bool := []
  length : List Bool := []
  reversed : List Bool := []
  count : List Bool := []
  output : List Bool := []

def config (label : Option Label) (t : Tapes) : Cfg :=
  ⟨label, none, fun
    | .input => t.input
    | .remaining => t.remaining
    | .length => t.length
    | .reversed => t.reversed
    | .count => t.count
    | .output => t.output⟩

def body (words : List (List Bool)) : List Bool :=
  words.flatMap fun word => ThresholdEncoding.unary word.length ++ word

def input (batches : List (List (List Bool))) : List Bool := batches.flatMap RawSATBatch.frameWords

end NPOracle.SATFrameMergeTM
