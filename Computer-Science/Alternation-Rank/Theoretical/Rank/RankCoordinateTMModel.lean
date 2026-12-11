import Theoretical.Rank.RankRowTMModel
import Theoretical.Rank.RankSignModel

namespace NPOracle.RankCoordinateTM

open Turing

inductive Cell where
  | marker
  | bit (value : Bool)
  deriving DecidableEq, Fintype

def wordBit (high : Bool) : Cell → Bool
  | .marker => high
  | .bit b => b

def assignment {n : Nat} (x : Transcript n) (j : Fin n) : List Cell :=
  (List.ofFn fun i => if i = j then Cell.marker else .bit (x i)).reverse

/-- The marker stays at the tested coordinate and carries no binary digit. -/
def next : List Cell → Option (List Cell)
  | [] => none
  | .marker :: xs => (next xs).map (.marker :: ·)
  | .bit false :: xs => some (.bit true :: xs)
  | .bit true :: xs => (next xs).map (.bit false :: ·)

def reset : List Cell → List Cell :=
  List.map fun c => match c with | .marker => .marker | .bit _ => .bit false

inductive Stack where
  | assignment | scratch | row (stack : RankRowTM.Stack)
  deriving DecidableEq, Fintype

inductive Label where
  | scan (high : Bool) | feed (high : Bool) | row (high : Bool) (label : RankRowTM.Label)
  | afterRow (high : Bool) | clearRow (high : Bool)
  | increment | restoreCarry (finished : Bool)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .assignment | .scratch => Cell
  | .row k => RankRowTM.Alphabet k

structure Verdict where
  positive : Bool
  negative : Bool
  low : Bool := false
  okay : Bool := true
  deriving Fintype

structure Register where
  verdict : Verdict
  row : RankRowTM.Register := RankRowTM.status true
  cell : Option Cell := none
  deriving Fintype

def status (v : Verdict) : Register := ⟨v, RankRowTM.status true, none⟩

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun r => status r.verdict) (.goto fun _ => l)

def reject : Code := .load (fun r => status { r.verdict with okay := false }) .halt

def liftRow (high : Bool) : RankRowTM.Code → Code
  | .push k f q => .push (.row k) (fun r => f r.row) (liftRow high q)
  | .peek k f q => .peek (.row k) (fun r v => { r with row := f r.row v }) (liftRow high q)
  | .pop k f q => .pop (.row k) (fun r v => { r with row := f r.row v }) (liftRow high q)
  | .load f q => .load (fun r => { r with row := f r.row }) (liftRow high q)
  | .branch f p q => .branch (fun r => f r.row) (liftRow high p) (liftRow high q)
  | .goto f => .goto (fun r => .row high (f r.row))
  | .halt => .goto fun _ => .afterRow high

def record (v : Verdict) (high result : Bool) : Verdict :=
  if high then { v with okay := v.okay && RankSign.allowed v.positive v.negative v.low result }
  else { v with low := result }

/-- Enumerate little-endian assignments, skipping the distinguished
coordinate in the carry. Each assignment supplies both settings of
that coordinate to a single compiled circuit field. -/
def instructions : Label → Code
  | .scan high =>
    .pop .assignment (fun r c => { r with cell := c })
      (.branch (fun r => r.cell.isSome)
        (.push .scratch (fun r => r.cell.getD .marker) (jump (.scan high)))
        (jump (.feed high)))
  | .feed high =>
    .pop .scratch (fun r c => { r with cell := c })
      (.branch (fun r => r.cell.isSome)
        (.push .assignment (fun r => r.cell.getD .marker)
          (.push (.row .prior) (fun r => wordBit high (r.cell.getD .marker)) (jump (.feed high))))
        (jump (.row high .field)))
  | .row high l => liftRow high (RankRowTM.instructions l)
  | .afterRow high =>
    .branch (fun r => r.row.output.isSome)
      (.load (fun r => { r with verdict := record r.verdict high (r.row.output.getD false) })
        (jump (.clearRow high))) reject
  | .clearRow high =>
    .pop (.row .unread) (fun r b => { r with cell := b.map .bit })
      (.branch (fun r => r.cell.isSome) (jump (.clearRow high))
        (jump (if high then .increment else .scan true)))
  | .increment =>
    .pop .assignment (fun r c => { r with cell := c })
      (.branch (fun r => r.cell.isNone) (jump (.restoreCarry true))
        (.branch (fun r => r.cell == some .marker)
          (.push .scratch (fun _ => .marker) (jump .increment))
          (.branch (fun r => r.cell == some (.bit true))
            (.push .scratch (fun _ => .bit false) (jump .increment))
            (.push .assignment (fun _ => .bit true) (jump (.restoreCarry false))))))
  | .restoreCarry finished =>
    .pop .scratch (fun r c => { r with cell := c })
      (.branch (fun r => r.cell.isSome)
        (.push .assignment (fun r => r.cell.getD .marker) (jump (.restoreCarry finished)))
        (if finished then .load (fun r => status r.verdict) .halt else jump (.scan false)))

def machine (positive negative : Bool) : FinTM2 where
  K := Stack
  k₀ := .assignment
  k₁ := .assignment
  Γ := Alphabet
  Λ := Label
  main := .scan false
  σ := Register
  initialState := status ⟨positive, negative, false, true⟩
  Γk₀Fin := inferInstanceAs (Fintype Cell)
  m := instructions

abbrev Cfg := TM2.Cfg Alphabet Label Register

structure Stacks where
  counter : List Cell := []
  scratch : List Cell := []

def stores (s : Stacks) (r : (k : RankRowTM.Stack) → List (RankRowTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .assignment => s.counter
  | .scratch => s.scratch
  | .row k => r k

def config (l : Option Label) (r : Register) (s : Stacks)
    (rowStacks : (k : RankRowTM.Stack) → List (RankRowTM.Alphabet k)) : Cfg :=
  ⟨l, r, stores s rowStacks⟩

def ready (l : Label) (v : Verdict) (s : Stacks) (field : List RankInstanceTM.Token)
    (word : List Bool := []) : Cfg :=
  config (some l) (status v) s (RankRowTM.start field word).stk

def start (field : List RankInstanceTM.Token) (positive negative : Bool) (layout : List Cell) : Cfg :=
  ready (.scan false) ⟨positive, negative, false, true⟩ { counter := layout } field

def accepted (c : Cfg) : Bool := c.var.verdict.okay

def assignmentTape (c : Cfg) : List Cell := c.stk .assignment

def fieldTape (c : Cfg) : List RankInstanceTM.Token := c.stk (.row .fields)

def iterationTime {n : Nat} (C : BooleanCircuit n) : Nat :=
  2 * RankRowTM.outputTime C + 8 * n + 10

end NPOracle.RankCoordinateTM
