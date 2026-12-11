import Theoretical.Rank.RankRowTMModel

namespace NPOracle.RankRowsTM

open Turing

inductive Stack where
  | witness | seen | width | reversed
  | row (stack : RankRowTM.Stack)
  deriving DecidableEq, Fintype

inductive Label where
  | next | readWord | prepareWord | row (label : RankRowTM.Label)
  | afterRow | clearRow | restoreWitness
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .width => Unit
  | .row k => RankRowTM.Alphabet k
  | _ => Bool

structure Verdict where
  okay : Bool := true
  previous : Option Bool := none
  deriving Fintype

def initial : Verdict := {}

def alternatesWith (previous : Option Bool) (out : Bool) : Bool :=
  previous.elim true (fun a => Bool.xor a out)

structure Register where
  row : RankRowTM.Register := RankRowTM.status true
  verdict : Verdict := initial
  bit : Option Bool := none
  deriving Fintype

def status (v : Verdict) : Register := { verdict := v }

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun r => status r.verdict) (.goto fun _ => l)

def reject : Code := .load (fun _ => status { okay := false }) .halt

def liftRow : RankRowTM.Code → Code
  | .push k f q => .push (.row k) (fun r => f r.row) (liftRow q)
  | .peek k f q => .peek (.row k) (fun r v => { r with row := f r.row v }) (liftRow q)
  | .pop k f q => .pop (.row k) (fun r v => { r with row := f r.row v }) (liftRow q)
  | .load f q => .load (fun r => { r with row := f r.row }) (liftRow q)
  | .branch f p q => .branch (fun r => f r.row) (liftRow p) (liftRow q)
  | .goto f => .goto (fun r => .row (f r.row))
  | .halt => .goto fun _ => .afterRow

/-- Read a row and copy it to the existing circuit checker. The first
row must be zero. Every later row compares its output with the saved
output of the preceding row. The input is restored after the last row. -/
def instructions : Label → Code
  | .next =>
    .peek .witness (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isNone && r.verdict.previous.isSome) (jump .restoreWitness)
        (.peek .width (fun r u => if u.isSome then { r with bit := none } else r)
          (.branch (fun r => r.bit.isSome) reject (jump .readWord))))
  | .readWord =>
    .pop .width (fun r u => { r with bit := u.map fun _ => true })
      (.branch (fun r => r.bit.isSome)
        (.pop .witness (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome)
            (.push .reversed (fun r => r.bit.getD false)
              (.push .seen (fun r => r.bit.getD false)
                (.load (fun r => { r with verdict :=
                  { r.verdict with okay := r.verdict.okay && (r.verdict.previous.isSome || !r.bit.getD false) } })
                  (jump .readWord)))) reject))
        (jump .prepareWord))
  | .prepareWord =>
    .pop .reversed (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .width (fun _ => ())
          (.push (.row .unread) (fun r => r.bit.getD false) (jump .prepareWord)))
        (jump (.row .field)))
  | .row l => liftRow (RankRowTM.instructions l)
  | .afterRow =>
    .branch (fun r => r.row.output.isSome)
      (.load (fun r => { r with verdict :=
        ⟨r.verdict.okay && r.row.legal && alternatesWith r.verdict.previous (r.row.output.getD false), r.row.output⟩ })
        (jump .clearRow))
      reject
  | .clearRow =>
    .pop (.row .unread) (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (jump .clearRow) (jump .next))
  | .restoreWitness =>
    .pop .seen (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .witness (fun r => r.bit.getD false) (jump .restoreWitness))
        (.load (fun r => status r.verdict) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .witness
  k₁ := .witness
  Γ := Alphabet
  Λ := Label
  main := .next
  σ := Register
  initialState := status initial
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  witness : List Bool := []
  seen : List Bool := []
  width : List Unit := []
  reversed : List Bool := []

def stores (s : Stacks) (r : (k : RankRowTM.Stack) → List (RankRowTM.Alphabet k)) : (k : Stack) → List (Alphabet k)
  | .witness => s.witness
  | .seen => s.seen
  | .width => s.width
  | .reversed => s.reversed
  | .row k => r k

def config (l : Option Label) (r : Register) (s : Stacks)
    (rowStacks : (k : RankRowTM.Stack) → List (RankRowTM.Alphabet k)) : TM2.Cfg Alphabet Label Register :=
  ⟨l, r, stores s rowStacks⟩

def ready (l : Label) (v : Verdict) (s : Stacks) (program : List RankInstanceTM.Token)
    (word : List Bool := []) : Cfg :=
  config (some l) (status v) s (RankRowTM.start program word).stk

def start (n : Nat) (program : List RankInstanceTM.Token) (bits : List Bool) : Cfg :=
  ready .next initial { width := List.replicate n (), witness := bits } program

def final (n : Nat) (program : List RankInstanceTM.Token) (bits : List Bool) (v : Verdict) : Cfg :=
  config none (status v) { width := List.replicate n (), witness := bits } (RankRowTM.start program []).stk

def accepted (c : Cfg) : Bool := (show Register from c.var).verdict.okay

def witnessTape (c : Cfg) : List Bool := c.stk .witness

def programTape (c : Cfg) : List RankInstanceTM.Token := c.stk (.row .fields)

/-- The parts of the certificate test that depend on one word at a time
or on the outputs of successive words. -/
def rowTest {n k : Nat} (out legal : Transcript n → Bool) (v : Fin (k + 1) → Transcript n) : Bool :=
  (List.finRange n).all (fun i => !(v 0 i)) &&
  (List.finRange k).all (fun i => Bool.xor (out (v i.castSucc)) (out (v i.succ))) &&
  (List.finRange (k + 1)).all (fun i => legal (v i))

def timeBound (I : ActualRankEncoding.Instance) (rows : Nat) : Nat :=
  rows * (RankRowTM.timeBound I + 4 * I.queries + 5) + 2

end NPOracle.RankRowsTM
