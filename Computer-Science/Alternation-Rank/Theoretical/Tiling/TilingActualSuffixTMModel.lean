import Theoretical.Tiling.TilingActualFieldsModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.TilingActualSuffixTM

open Turing ThresholdEncoding

inductive Stack where
  | arity | projection | retained | formula | threshold | backward | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.arity,.projection,.retained,.formula,.threshold,.backward,.output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .arity | .projection | .retained => Unit
  | _ => Bool

inductive Label where
  | start | wire (last : Bool) | field (threshold : Bool) | reverse
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)
def emit (b : Bool) (next : Code) : Code := .push .backward (fun _ => b) next
def fieldSlot (threshold : Bool) : Stack := if threshold then .threshold else .formula
def wireSlot (last : Bool) : Stack := if last then .projection else .arity
def readField (threshold : Bool) : Option Bool → Option (Alphabet (fieldSlot threshold)) → Option Bool := by
  cases threshold <;> exact fun _ b => b

def instructions : Label → Code
  | .start => emit true (emit false (jump (.wire false)))
  | .wire last => .pop (wireSlot last) (fun _ x => some x.isSome)
      (.branch (fun r => r == some true)
        (if last then emit true (jump (.wire true))
          else .push .projection (fun _ => ()) (.push .retained (fun _ => ()) (emit true (jump (.wire false)))))
        (emit false (jump (.field last))))
  | .field threshold => .pop (fieldSlot threshold) (readField threshold)
      (.branch Option.isSome (.push .backward (Option.getD · false) (jump (.field threshold)))
        (if threshold then jump .reverse else emit false (jump (.wire true))))
  | .reverse => .pop .backward (fun _ b => b)
      (.branch Option.isSome (.push .output (Option.getD · false) (jump .reverse)) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .arity
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

structure Tapes where
  arity : List Unit := []
  projection : List Unit := []
  retained : List Unit := []
  formula : List Bool := []
  threshold : List Bool := []
  backward : List Bool := []
  output : List Bool := []

def configure (l : Option Label) (s : Tapes) : Cfg := ⟨l,none,fun
  | .arity => s.arity
  | .projection => s.projection
  | .retained => s.retained
  | .formula => s.formula
  | .threshold => s.threshold
  | .backward => s.backward
  | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := configure (some l) s
def start (q : Nat) (formula threshold : List Bool) : Cfg :=
  ready .start { arity := List.replicate q (), formula := formula, threshold := threshold }

def suffix (q : Nat) (formula threshold : List Bool) : List Bool :=
  unary 1 ++ unary q ++ formula ++ unary 0 ++ unary q ++ threshold

def final (q : Nat) (formula threshold : List Bool) : Cfg :=
  configure none { retained := List.replicate q (), output := suffix q formula threshold }

def timeBound (q : Nat) (formula threshold : List Bool) : Nat :=
  2*(suffix q formula threshold).length+1

end NPOracle.GridTiling.TilingActualSuffixTM
