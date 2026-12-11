import Theoretical.Rank.RankCoordinateTMModel

namespace NPOracle.RankSignRowTM

open Turing

inductive Stack where
  | positive | negative | part (past : Bool) | scratch | coordinate (stack : RankCoordinateTM.Stack)
  deriving DecidableEq, Fintype

inductive Label where
  | next | copy (past : Bool) | restore (past : Bool)
  | coordinate (label : RankCoordinateTM.Label) | afterCoordinate | clearAssignment
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .positive | .negative => Bool
  | .part _ | .scratch => Unit
  | .coordinate k => RankCoordinateTM.Alphabet k

structure Register where
  okay : Bool := true
  positive : Bool := false
  negative : Bool := false
  present : Bool := false
  coordinate : RankCoordinateTM.Register := RankCoordinateTM.status ⟨false, false, false, true⟩
  deriving Fintype

def status (okay : Bool) (positive negative : Bool := false) : Register :=
  { okay := okay, positive := positive, negative := negative }

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun r => status r.okay r.positive r.negative) (.goto fun _ => l)

def reject : Code := .load (fun _ => status false) .halt

def popUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun r c => { r with present := c.isSome }) (.branch (fun r => r.present) yes no)

def liftCoordinate : RankCoordinateTM.Code → Code
  | .push k f q => .push (.coordinate k) (fun r => f r.coordinate) (liftCoordinate q)
  | .peek k f q => .peek (.coordinate k) (fun r c => { r with coordinate := f r.coordinate c }) (liftCoordinate q)
  | .pop k f q => .pop (.coordinate k) (fun r c => { r with coordinate := f r.coordinate c }) (liftCoordinate q)
  | .load f q => .load (fun r => { r with coordinate := f r.coordinate }) (liftCoordinate q)
  | .branch f p q => .branch (fun r => f r.coordinate) (liftCoordinate p) (liftCoordinate q)
  | .goto f => .goto fun r => .coordinate (f r.coordinate)
  | .halt => .goto fun _ => .afterCoordinate

/-- Read the relevant prefix of each sign row. A unary split gives the
number of zeros to place on either side of the tested coordinate's marker. -/
def instructions : Label → Code
  | .next => popUnit (.part false)
      (.pop .positive (fun r b => { r with positive := b.getD false, present := b.isSome })
        (.branch (fun r => r.present)
          (.pop .negative (fun r b => { r with negative := b.getD false, present := b.isSome })
            (.branch (fun r => r.present) (jump (.copy true)) reject)) reject))
      (.load (fun r => status r.okay) .halt)
  | .copy past => popUnit (.part past)
      (.push .scratch (fun _ => ())
        (.push (.coordinate .assignment) (fun _ => .bit false) (jump (.copy past))))
      (jump (.restore past))
  | .restore past => popUnit .scratch
      (.push (.part past) (fun _ => ()) (jump (.restore past)))
      (if past then .push (.coordinate .assignment) (fun _ => .marker) (jump (.copy false))
       else .load (fun r =>
         let coordinate := RankCoordinateTM.status ⟨r.positive, r.negative, false, true⟩
         { status r.okay with coordinate := coordinate })
         (.goto fun _ => .coordinate (.scan false)))
  | .coordinate l => liftCoordinate (RankCoordinateTM.instructions l)
  | .afterCoordinate =>
      .load (fun r => status (r.okay && r.coordinate.verdict.okay)) (.goto fun _ => .clearAssignment)
  | .clearAssignment => popUnit (.coordinate .assignment) (jump .clearAssignment)
      (.push (.part true) (fun _ => ()) (jump .next))

def machine : FinTM2 where
  K := Stack
  k₀ := .positive
  k₁ := .positive
  Γ := Alphabet
  Λ := Label
  main := .next
  σ := Register
  initialState := status true
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := TM2.Cfg Alphabet Label Register

structure Stacks where
  positive : List Bool := []
  negative : List Bool := []
  past : List Unit := []
  future : List Unit := []
  scratch : List Unit := []

def stores (s : Stacks) (p : (k : RankCoordinateTM.Stack) → List (RankCoordinateTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .positive => s.positive
  | .negative => s.negative
  | .part true => s.past
  | .part false => s.future
  | .scratch => s.scratch
  | .coordinate k => p k

def config (l : Option Label) (r : Register) (s : Stacks)
    (p : (k : RankCoordinateTM.Stack) → List (RankCoordinateTM.Alphabet k)) : Cfg :=
  ⟨l, r, stores s p⟩

def fieldStacks (field : List RankInstanceTM.Token) (layout : List RankCoordinateTM.Cell := []) :
    (k : RankCoordinateTM.Stack) → List (RankCoordinateTM.Alphabet k) :=
  RankCoordinateTM.stores { counter := layout } (RankRowTM.start field []).stk

def ready (l : Label) (r : Register) (s : Stacks) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell := []) : Cfg :=
  config (some l) r s (fieldStacks field layout)

def start (n : Nat) (field : List RankInstanceTM.Token) (positive negative : List Bool) : Cfg :=
  ready .next (status true) { positive := positive, negative := negative, future := List.replicate n () } field

def final (n : Nat) (field : List RankInstanceTM.Token) (positive negative : List Bool) (okay : Bool) : Cfg :=
  config none (status okay) { positive := positive, negative := negative, past := List.replicate n () }
    (fieldStacks field)

def iterationTime {n : Nat} (C : BooleanCircuit n) : Nat :=
  2 ^ (n - 1) * RankCoordinateTM.iterationTime C + 3 * n + 6

def rowTime {n : Nat} (C : BooleanCircuit n) : Nat := n * iterationTime C + 1

end NPOracle.RankSignRowTM
