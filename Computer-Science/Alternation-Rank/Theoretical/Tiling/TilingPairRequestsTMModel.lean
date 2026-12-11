import Theoretical.Tiling.TilingLocalTestTMModel

namespace NPOracle.GridTiling.TilingPairRequestsTM

open Turing ThresholdEncoding

inductive Stack where
  | rules | rowFlags | colFlags | savedCols | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.rules, .rowFlags, .colFlags, .savedCols, .reversed, .output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .reversed | .output => TilingLocalTestTM.Test
  | _ => Bool

inductive Label where
  | row | cell | restore | finish
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.row, .cell, .restore, .finish]
  (by intro k; cases k <;> simp)

structure Register where
  source : Bool := false
  target : Bool := false
  bit : Option Bool := none
  test : Option TilingLocalTestTM.Test := none
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun r => { source := r.source }) (.goto fun _ => l)

def instructions : Label → Code
  | .row =>
    .pop .rowFlags (fun _ x => { bit := x }) (.branch (fun r => r.bit.isSome)
      (.load (fun r => { source := r.bit.getD false }) (.goto fun _ => .cell))
      (jump .finish))
  | .cell =>
    .pop .colFlags (fun r x => { r with bit := x }) (.branch (fun r => r.bit.isSome)
      (.load (fun r => { source := r.source, target := r.bit.getD false })
        (.pop .rules (fun r x => { r with bit := x })
          (.push .reversed (fun r => .forbidden (r.bit.getD false) r.source !r.target)
            (.push .savedCols (fun r => r.target) (jump .cell)))))
      (jump .restore))
  | .restore =>
    .pop .savedCols (fun r x => { r with bit := x }) (.branch (fun r => r.bit.isSome)
      (.push .colFlags (fun r => r.bit.getD false) (jump .restore))
      (.load (fun _ => {}) (.goto fun _ => .row)))
  | .finish =>
    .pop .reversed (fun _ x => { test := x }) (.branch (fun r => r.test.isSome)
      (.push .output (fun r => r.test.getD (.literal false)) (jump .finish))
      (.load (fun _ => {}) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .rules
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .row
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  rules : List Bool := []
  rows : List Bool := []
  columns : List Bool := []
  saved : List Bool := []
  reversed : List TilingLocalTestTM.Test := []
  output : List TilingLocalTestTM.Test := []

def config (l : Option Label) (source : Bool) (s : Tapes) : Cfg :=
  ⟨l, { source }, fun
    | .rules => s.rules
    | .rowFlags => s.rows
    | .colFlags => s.columns
    | .savedCols => s.saved
    | .reversed => s.reversed
    | .output => s.output⟩

def ready (l : Label) (source : Bool) (s : Tapes) : Cfg := config (some l) source s

structure Row where
  source : Bool
  rules : List Bool

def Row.requests (columns : List Bool) (row : Row) : List TilingLocalTestTM.Test :=
  List.zipWith (fun allowed target => .forbidden allowed row.source !target) row.rules columns

def start (rows : List Row) (columns tail : List Bool) : Cfg :=
  ready .row false { rows := rows.map Row.source, columns, rules := rows.flatMap Row.rules ++ tail }

def final (rows : List Row) (columns tail : List Bool) : Cfg :=
  config none false { columns, rules := tail, output := rows.flatMap (Row.requests columns) }

def timeBound (rows columns : Nat) : Nat := 6 * (rows + 1) * (columns + 1)

def equalityFlags {d : Nat} (tile : Fin d) : List Bool := List.ofFn fun i : Fin d => tile == i

def gridRows {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) : List Row :=
  (List.finRange d).map fun a => ⟨tile == a, List.ofFn (permitted T m.1 a)⟩

def gridStart {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) : Cfg :=
  ready .row false {
    rows := equalityFlags tile
    columns := equalityFlags tile
    rules := encodeTable (permitted T m.1) ++ tail }

def gridRequests {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) : List TilingLocalTestTM.Test :=
  List.ofFn fun slot : Fin (d*d) =>
    let (a, b) := finProdFinEquiv.symm slot
    .forbidden (permitted T m.1 a b) (tile == a) (!(tile == b))

end NPOracle.GridTiling.TilingPairRequestsTM
