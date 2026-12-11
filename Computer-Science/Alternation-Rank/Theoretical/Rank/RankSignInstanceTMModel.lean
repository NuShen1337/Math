import Theoretical.Rank.RankSignRowTMModel

namespace NPOracle.RankSignInstanceTM

open Turing

inductive Stack where
  | rows | usedRows | width | usedWidth | reversedSigns | program | reversedField
  | row (stack : RankSignRowTM.Stack)
  deriving DecidableEq, Fintype

inductive Label where
  | copyWidth | planeRow | planeColumn | restoreWidth | restoreRows | writePositive
  | nextField | readField | installField | row (label : RankSignRowTM.Label)
  | afterRow | clearField | skipPadding | restorePadding | advanceArity
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .rows | .usedRows | .width | .usedWidth => Unit
  | .reversedSigns => Bool
  | .program | .reversedField => RankInstanceTM.Token
  | .row k => RankSignRowTM.Alphabet k

structure Register where
  okay : Bool := true
  present : Bool := false
  bit : Option Bool := none
  token : Option RankInstanceTM.Token := none
  row : RankSignRowTM.Register := RankSignRowTM.status true
  deriving Fintype

def status (okay : Bool) : Register := { okay := okay }

abbrev Code := TM2.Stmt Alphabet Label Register

def fieldStack : Stack := .row (.coordinate (.row .fields))

def jump (l : Label) : Code := .load (fun r => status r.okay) (.goto fun _ => l)

def reject : Code := .load (fun _ => status false) .halt

def popUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun r c => { r with present := c.isSome }) (.branch (fun r => r.present) yes no)

def liftRow : RankSignRowTM.Code → Code
  | .push k f q => .push (.row k) (fun r => f r.row) (liftRow q)
  | .peek k f q => .peek (.row k) (fun r c => { r with row := f r.row c }) (liftRow q)
  | .pop k f q => .pop (.row k) (fun r c => { r with row := f r.row c }) (liftRow q)
  | .load f q => .load (fun r => { r with row := f r.row }) (liftRow q)
  | .branch f p q => .branch (fun r => f r.row) (liftRow p) (liftRow q)
  | .goto f => .goto fun r => .row (f r.row)
  | .halt => .goto fun _ => .afterRow

def isInstruction : Option RankInstanceTM.Token → Bool
  | some (.instruction _) => true
  | _ => false

/-- Separate the two sign planes, then consume the local programs and
their sign rows in order. The final output circuit is not a local field. -/
def instructions : Label → Code
  | .copyWidth => popUnit .rows (.push .usedRows (fun _ => ()) (.push .width (fun _ => ()) (jump .copyWidth)))
      (jump .restoreRows)
  | .planeRow => popUnit .rows (.push .usedRows (fun _ => ()) (jump .planeColumn))
      (jump .writePositive)
  | .planeColumn => popUnit .width
      (.pop (.row .negative) (fun r b => { r with bit := b })
        (.branch (fun r => r.bit.isSome)
          (.push .reversedSigns (fun r => r.bit.getD false)
            (.push .usedWidth (fun _ => ()) (jump .planeColumn))) reject))
      (jump .restoreWidth)
  | .restoreWidth => popUnit .usedWidth (.push .width (fun _ => ()) (jump .restoreWidth)) (jump .planeRow)
  | .restoreRows => popUnit .usedRows (.push .rows (fun _ => ()) (jump .restoreRows)) (jump .planeRow)
  | .writePositive => .pop .reversedSigns (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push (.row .positive) (fun r => r.bit.getD false) (jump .writePositive))
        (jump .restorePadding))
  | .nextField => .peek .rows (fun r c => { r with present := c.isSome })
      (.branch (fun r => r.present)
        (.pop .program (fun r t => { r with token := t })
          (.branch (fun r => r.token == some .boundary)
            (.push .reversedField (fun _ => .boundary) (jump .readField)) reject))
        (.load (fun r => status r.okay) .halt))
  | .readField => .peek .program (fun r t => { r with token := t })
      (.branch (fun r => isInstruction r.token)
        (.pop .program (fun r _ => r)
          (.push .reversedField (fun r => r.token.getD .boundary) (jump .readField)))
        (jump .installField))
  | .installField => .pop .reversedField (fun r t => { r with token := t })
      (.branch (fun r => r.token.isSome) (.push fieldStack (fun r => r.token.getD .boundary) (jump .installField))
        (jump (.row .next)))
  | .row l => liftRow (RankSignRowTM.instructions l)
  | .afterRow => .load (fun r => status (r.okay && r.row.okay)) (.goto fun _ => .clearField)
  | .clearField => popUnit fieldStack (jump .clearField) (jump .skipPadding)
  | .skipPadding => popUnit .rows
      (.pop (.row .positive) (fun r b => { r with present := b.isSome })
        (.branch (fun r => r.present)
          (.pop (.row .negative) (fun r b => { r with present := b.isSome })
            (.branch (fun r => r.present) (.push .usedRows (fun _ => ()) (jump .skipPadding)) reject)) reject))
      (popUnit .usedRows (jump .advanceArity) reject)
  | .advanceArity => popUnit (.row (.part true)) (.push (.row (.part false)) (fun _ => ()) (jump .advanceArity))
      (.push (.row (.part false)) (fun _ => ()) (jump .restorePadding))
  | .restorePadding => popUnit .usedRows (.push .rows (fun _ => ()) (jump .restorePadding)) (jump .nextField)

def machine : FinTM2 where
  K := Stack
  k₀ := .row .negative
  k₁ := .row .negative
  Γ := Alphabet
  Λ := Label
  main := .copyWidth
  σ := Register
  initialState := status true
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := TM2.Cfg Alphabet Label Register

structure Stacks where
  rows : List Unit := []
  usedRows : List Unit := []
  width : List Unit := []
  usedWidth : List Unit := []
  reversedSigns : List Bool := []
  program : List RankInstanceTM.Token := []
  reversedField : List RankInstanceTM.Token := []

def stores (s : Stacks) (r : (k : RankSignRowTM.Stack) → List (RankSignRowTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .rows => s.rows
  | .usedRows => s.usedRows
  | .width => s.width
  | .usedWidth => s.usedWidth
  | .reversedSigns => s.reversedSigns
  | .program => s.program
  | .reversedField => s.reversedField
  | .row k => r k

def config (l : Option Label) (r : Register) (s : Stacks)
    (rowStacks : (k : RankSignRowTM.Stack) → List (RankSignRowTM.Alphabet k)) : Cfg :=
  ⟨l, r, stores s rowStacks⟩

def start (n : Nat) (program : List RankInstanceTM.Token) (signs : List Bool) : Cfg :=
  config (some .copyWidth) (status true) { rows := List.replicate n (), program := program }
    (RankSignRowTM.stores { negative := signs } (RankSignRowTM.fieldStacks []))

def accepted (c : Cfg) : Bool := c.var.okay

def outputTape (c : Cfg) : List RankInstanceTM.Token := c.stk .program

def final (I : ActualRankEncoding.Instance) (okay : Bool) : Cfg :=
  config none (status okay) { width := List.replicate I.queries (), program := RankInstanceTM.fieldCode I.outputCircuit }
    (RankSignRowTM.stores { future := List.replicate I.queries () } (RankSignRowTM.fieldStacks []))

def fieldTime {n : Nat} (queries : Nat) (C : BooleanCircuit n) : Nat :=
  RankSignRowTM.rowTime C + 3 * (RankInstanceTM.fieldCode C).length + 2 * queries + 6

def timeBound (I : ActualRankEncoding.Instance) : Nat :=
  I.queries * (3 * I.queries + 6) + 5 +
    ((List.finRange I.queries).map fun i => fieldTime I.queries (I.localCircuit i)).sum + 1

end NPOracle.RankSignInstanceTM
