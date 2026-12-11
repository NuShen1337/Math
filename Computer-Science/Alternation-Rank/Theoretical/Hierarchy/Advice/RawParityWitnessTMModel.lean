import Theoretical.Hierarchy.Advice.RawParityWitnessModel
import Theoretical.Machines.Circuits.RawCircuitTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.RawParityWitnessTM

open Turing StackPhaseLink

inductive Label where
  | evaluate (l : RawCircuitTM.Label)
  | padding
  deriving DecidableEq, Fintype

abbrev Stack := RawCircuitTM.Stack
abbrev Alphabet := RawCircuitTM.Alphabet
abbrev Register := RawCircuitTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def evaluation : Phase Alphabet RawCircuitTM.Label Register Alphabet Label Register where
  slot := id
  alphabet _ := rfl
  load := id
  save := id
  label := .evaluate
  stop := .padding

def jumpPadding : Code := .load (fun _ => RawCircuitTM.clear) (.goto fun _ => .padding)

def instructions : Label → Code
  | .evaluate l => code evaluation (RawCircuitTM.instructions l)
  | .padding =>
    .pop (.compiler .source) (fun r b => { r with bit := b })
      (.branch (fun r => r.bit == some true)
        (.pop .results (fun r _ => r) (.push .results (fun _ => false) jumpPadding))
        (.branch (fun r => r.bit.isSome) jumpPadding (.load (fun _ => RawCircuitTM.clear) .halt)))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .compiler .source
  k₁ := .results
  main := .evaluate RawCircuitTM.machine.main
  initialState := RawCircuitTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def pending (padding : List Bool) (value : Bool) : Cfg :=
  ⟨some .padding, RawCircuitTM.clear, (RawCircuitTM.result padding value).stk⟩

def witnessTail {n width : Nat} (h : n ≤ width) (witness : Fin width → Bool) : List Bool :=
  List.ofFn (fun i : Fin (width - n) => witness ((i.natAdd n).cast (Nat.add_sub_of_le h)))

/-- The machine receives the assignment prefix between the arity and
body. It reads the unused witness bits from the same tape after the
circuit parser finishes. -/
def preparedInput {n width : Nat} (C : BooleanCircuit n) (h : n ≤ width) (witness : Fin width → Bool) : List Bool :=
  RawCircuitTM.input (fun i => witness (i.castLE h)) (ActualRankEncoding.encodeCircuit C ++ witnessTail h witness)

def timeBound (length : Nat) : Nat := 32 * (2 * length + 1) ^ 2 + length + 1

end NPOracle.RawParityWitnessTM
