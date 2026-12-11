import Theoretical.Tiling.TilingFormulaEncodingModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.TilingOutputTM

open Turing ThresholdEncoding

inductive Field where
  | signs | formula | threshold
  deriving DecidableEq

inductive Stack where
  | queries | outputWire | field (f : Field) | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.queries, .outputWire, .field .signs, .field .formula, .field .threshold, .reversed, .output]
  (by intro k; cases k with | field f => cases f <;> simp | _ => simp)

abbrev Alphabet : Stack → Type
  | .queries | .outputWire => Unit
  | _ => Bool

inductive Label where
  | queries | outputWire | stream (f : Field) | reverse
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.queries, .outputWire, .stream .signs, .stream .formula, .stream .threshold, .reverse]
  (by intro k; cases k with | stream f => cases f <;> simp | _ => simp)

structure Register where
  bit : Option Bool := none
  hasUnit : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], next => next
  | b :: rest, next => .push .reversed (fun _ => b) (emit rest next)

def Field.next : Field → Code
  | .signs => emit [true, false] (jump .outputWire)
  | .formula => jump (.stream .threshold)
  | .threshold => jump .reverse

/-- Assemble the one-gate output-circuit format. The query counter also
provides the index of the new gate in that format. -/
def instructions : Label → Code
  | .queries =>
    .pop .queries (fun r n => { r with hasUnit := n.isSome })
      (.branch (fun r => r.hasUnit) (.push .outputWire (fun _ => ()) (emit [true] (jump .queries)))
        (emit [false] (jump (.stream .signs))))
  | .outputWire =>
    .pop .outputWire (fun r n => { r with hasUnit := n.isSome })
      (.branch (fun r => r.hasUnit) (emit [true] (jump .outputWire)) (emit [false] (jump (.stream .formula))))
  | .stream f =>
    .pop (.field f) (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .reversed (fun r => r.bit.getD false) (jump (.stream f))) f.next)
  | .reverse =>
    .pop .reversed (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .reverse))
        (.load (fun _ => clear) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .queries
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .queries
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

structure Tapes where
  queries : List Unit := []
  outputWire : List Unit := []
  fields : Field → List Bool := fun _ => []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg :=
  ⟨l, r, fun k => match k with
    | .queries => s.queries | .outputWire => s.outputWire | .field f => s.fields f
    | .reversed => s.reversed | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) clear s

def start (q : Nat) (signs formula threshold : List Bool) : Cfg :=
  ready .queries { queries := List.replicate q (), fields := fun f => match f with
    | .signs => signs | .formula => formula | .threshold => threshold }

def packed (q : Nat) (signs formula threshold : List Bool) : List Bool :=
  unary q ++ signs ++ unary 1 ++ unary q ++ formula ++ threshold

def final (q : Nat) (signs formula threshold : List Bool) : Cfg :=
  config none clear { output := packed q signs formula threshold }

def timeBound (q : Nat) (signs formula threshold : List Bool) : Nat :=
  2 * (packed q signs formula threshold).length + 2

end NPOracle.GridTiling.TilingOutputTM
