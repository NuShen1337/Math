import Theoretical.Machines.SAT.SATQueryCertificateModel

namespace NPOracle.BitPairFrameTM

open Turing

inductive Stack where
  | left | right | leftReverse | rightReverse | width | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.left, .right, .leftReverse, .rightReverse, .width, .output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .width => Unit
  | _ => Bool

inductive Label where
  | readLeft | readRight | restoreRight | restoreLeft | header
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.readLeft, .readRight, .restoreRight, .restoreLeft, .header]
  (by intro l; cases l <;> simp)

abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def instructions : Label → Code
  | .readLeft => .pop .left (fun _ b => b)
      (.branch Option.isSome
        (.push .leftReverse (·.getD false) (.push .width (fun _ => ()) (jump .readLeft)))
        (jump .readRight))
  | .readRight => .pop .right (fun _ b => b)
      (.branch Option.isSome (.push .rightReverse (·.getD false) (jump .readRight)) (jump .restoreRight))
  | .restoreRight => .pop .rightReverse (fun _ b => b)
      (.branch Option.isSome (.push .output (·.getD false) (jump .restoreRight)) (jump .restoreLeft))
  | .restoreLeft => .pop .leftReverse (fun _ b => b)
      (.branch Option.isSome (.push .output (·.getD false) (jump .restoreLeft))
        (.push .output (fun _ => false) (jump .header)))
  | .header => .pop .width (fun _ t => some t.isSome)
      (.branch (· == some true) (.push .output (fun _ => true) (jump .header)) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := .left
  k₁ := .output
  main := .readLeft
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  left : List Bool := []
  right : List Bool := []
  leftReverse : List Bool := []
  rightReverse : List Bool := []
  width : List Unit := []
  output : List Bool := []

def config (l : Option Label) (t : Tapes) : Cfg := ⟨l, none, fun
  | .left => t.left
  | .right => t.right
  | .leftReverse => t.leftReverse
  | .rightReverse => t.rightReverse
  | .width => t.width
  | .output => t.output⟩

def start (left right : List Bool) : Cfg := config (some .readLeft) { left := left, right := right }
def final (output : List Bool) : Cfg := config none { output := output }

def timeBound (left right : Nat) : Nat := 3 * left + 2 * right + 5

end NPOracle.BitPairFrameTM
