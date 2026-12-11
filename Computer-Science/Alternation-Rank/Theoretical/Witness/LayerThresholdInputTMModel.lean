import Theoretical.Witness.LayerThresholdBitsModel
import Theoretical.Machines.Core.ClockedLayerMarkTMModel

namespace NPOracle.OracleDiagonal.LayerThresholdInputTM

open Turing

inductive Slot where
  | raw | width | little | digits | marks | reversedAddress
  deriving DecidableEq

instance : Fintype Slot := Fintype.ofList [.raw, .width, .little, .digits, .marks, .reversedAddress]
  (by intro k; cases k <;> simp)

inductive Label where
  | tag | reverse | subtract | check | build | ready
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.tag, .reverse, .subtract, .check, .build, .ready]
  (by intro l; cases l <;> simp)

structure Register where
  bit : Option Bool := none
  borrow : Bool := true
  result : Option Bool := none
  deriving Fintype

abbrev Alphabet := fun _ : Slot => Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (next : Label) : Code :=
  .load (fun r => {r with bit := none}) (.goto fun _ => next)

def read (slot : Slot) (next : Code) : Code := .pop slot (fun r x => {r with bit := x}) next

def finish (verdict : Bool) : Code := .load (fun _ => {result := some verdict}) .halt

def pushMarks (next : Code) : Code :=
  .push .marks (fun _ => true) (.push .marks (fun _ => true) (.push .marks (fun _ => true) (.push .marks (fun _ => true) next)))

def pushDigit (slot : Slot) (next : Code) : Code := .push slot (fun r => r.bit.getD false) next

/-- Parse a unary layer tag, then test the original threshold against the
layer width. The positive in-range case leaves the predecessor bits in
the reversed address, along with four fresh guess positions per tag bit. -/
def instructions : Label → Code
  | .tag => read .raw (.branch (fun r => r.bit == some true)
      (.push .width (fun _ => true) (.push .reversedAddress (fun _ => true) (pushMarks (jump .tag))))
      (.branch (·.bit.isSome) (.push .reversedAddress (fun _ => false) (jump .reverse)) (finish false)))
  | .reverse => read .raw (.branch (·.bit.isSome) (pushDigit .little (jump .reverse)) (jump .subtract))
  | .subtract => read .width (.branch (·.bit.isSome)
      (read .little (.push .digits (fun r => r.bit.getD false != r.borrow)
        (.load (fun r => {r with borrow := r.borrow && !(r.bit.getD false)}) (jump .subtract))))
      (jump .check))
  | .check => read .little (.branch (fun r => r.bit == some true) (finish false)
      (.branch (·.bit.isSome) (jump .check) (.branch (·.borrow) (finish true) (jump .build))))
  | .build => read .digits (.branch (·.bit.isSome) (pushDigit .reversedAddress (jump .build)) (jump .ready))
  | .ready => .halt

abbrev machine : FinTM2 where
  K := Slot
  k₀ := .raw
  k₁ := .reversedAddress
  Γ := Alphabet
  Λ := Label
  main := .tag
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  raw : List Bool := []
  width : Nat := 0
  little : List Bool := []
  digits : List Bool := []
  marks : Nat := 0
  revAddress : List Bool := []

def tapes (t : Tapes) : Slot → List Bool
  | .raw => t.raw
  | .width => List.replicate t.width true
  | .little => t.little
  | .digits => t.digits
  | .marks => List.replicate t.marks true
  | .reversedAddress => t.revAddress

def cfg (l : Option Label) (borrow : Bool) (t : Tapes) (result : Option Bool := none) : Cfg :=
  ⟨l, {borrow := borrow, result := result}, tapes t⟩

end NPOracle.OracleDiagonal.LayerThresholdInputTM
