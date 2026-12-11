import Theoretical.Machines.Core.ThresholdEncodingModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.RankPairTM

open Turing

inductive Delta where
  | same | rise | fall
  deriving DecidableEq

instance : Fintype Delta := Fintype.ofList [.same, .rise, .fall] (by intro d; cases d <;> simp)

def difference (x y : Bool) : Delta :=
  if x then (if y then .same else .fall) else (if y then .rise else .same)

def obstructs (negative : Bool) (d : Delta) (b : Bool) : Bool :=
  b && d == (if negative then Delta.rise else Delta.fall)

def rowMark (negative : Bool) (current : Delta) (bad : Bool) : Bool :=
  if negative then bad else (current == Delta.fall) && !bad

inductive Stack where
  | signs | left | right | past | future | pastScratch | futureScratch | positiveMarks | negativeMarks
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.signs, .left, .right, .past, .future, .pastScratch, .futureScratch, .positiveMarks, .negativeMarks]
  (by intro k; cases k <;> simp)

inductive Label where
  | loadPair | makeForward
  | row (negative : Bool)
  | past (negative : Bool)
  | future (negative : Bool)
  | restoreFuture (negative : Bool)
  | record (negative : Bool)
  | restorePast (negative : Bool)
  | resetPast | restart | combine
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .past | .future | .pastScratch | .futureScratch => Delta
  | _ => Bool

structure Register where
  left : Option Bool := none
  bit : Option Bool := none
  delta : Option Delta := none
  bad : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def keepBad (l : Label) : Code := .load (fun r => { clear with bad := r.bad }) (.goto fun _ => l)

def reject : Code := .load (fun _ => clear) .halt

def accept : Code := .load (fun _ => { clear with accepted := true }) .halt

def markStack (negative : Bool) : Stack := if negative then .negativeMarks else .positiveMarks

theorem markAlphabet (negative : Bool) : Bool = Alphabet (markStack negative) := by cases negative <;> rfl

def pushMark (negative : Bool) : Code :=
  .push (markStack negative) (fun r =>
      cast (markAlphabet negative) (rowMark negative (r.delta.getD .same) r.bad))
    (jump (.restorePast negative))

/-- Scan the two raw sign planes in row-major order. The past stack holds
exactly the positions strictly before the current row. The future portion
of each row is consumed as padding and contributes no comparison. -/
def instructions : Label → Code
  | .loadPair =>
    .pop .left (fun r b => { r with left := b })
      (.pop .right (fun r b => { r with bit := b })
        (.branch (fun r => r.left.isSome && r.bit.isSome)
          (.push .futureScratch (fun r => difference (r.left.getD false) (r.bit.getD false)) (jump .loadPair))
          (.branch (fun r => r.left.isNone && r.bit.isNone) (jump .makeForward) reject)))
  | .makeForward =>
    .pop .futureScratch (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome) (.push .future (fun r => r.delta.getD .same) (jump .makeForward))
        (jump (.row false)))
  | .row negative =>
    .peek .future (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome) (jump (.past negative))
        (jump (if negative then .combine else .resetPast)))
  | .past negative =>
    .pop .past (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome)
        (.pop .signs (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome)
            (.push .pastScratch (fun r => r.delta.getD .same)
              (.load (fun r => { r with bad := r.bad || obstructs negative (r.delta.getD .same) (r.bit.getD false) })
                (keepBad (.past negative)))) reject))
        (keepBad (.future negative)))
  | .future negative =>
    .pop .future (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome)
        (.pop .signs (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome)
            (.push .futureScratch (fun r => r.delta.getD .same) (keepBad (.future negative))) reject))
        (keepBad (.restoreFuture negative)))
  | .restoreFuture negative =>
    .pop .futureScratch (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome)
        (.push .future (fun r => r.delta.getD .same) (keepBad (.restoreFuture negative)))
        (keepBad (.record negative)))
  | .record negative =>
    .pop .future (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome) (.push .past (fun r => r.delta.getD .same) (pushMark negative)) reject)
  | .restorePast negative =>
    .pop .pastScratch (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome) (.push .past (fun r => r.delta.getD .same) (jump (.restorePast negative)))
        (jump (.row negative)))
  | .resetPast =>
    .pop .past (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome) (.push .futureScratch (fun r => r.delta.getD .same) (jump .resetPast))
        (jump .restart))
  | .restart =>
    .pop .futureScratch (fun r d => { r with delta := d })
      (.branch (fun r => r.delta.isSome) (.push .future (fun r => r.delta.getD .same) (jump .restart))
        (jump (.row true)))
  | .combine =>
    .pop .positiveMarks (fun r b => { r with left := b })
      (.pop .negativeMarks (fun r b => { r with bit := b })
        (.branch (fun r => r.left.isSome && r.bit.isSome)
          (.branch (fun r => !r.left.getD false || r.bit.getD false) (jump .combine) reject)
          (.branch (fun r => r.left.isNone && r.bit.isNone) accept reject)))

def machine : FinTM2 where
  K := Stack
  k₀ := .signs
  k₁ := .signs
  Γ := Alphabet
  Λ := Label
  main := .loadPair
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  signs : List Bool := []
  left : List Bool := []
  right : List Bool := []
  past : List Delta := []
  future : List Delta := []
  pastScratch : List Delta := []
  futureScratch : List Delta := []
  positiveMarks : List Bool := []
  negativeMarks : List Bool := []

def stores (s : Stacks) : (k : Stack) → List (Alphabet k)
    | .signs => s.signs | .left => s.left | .right => s.right
    | .past => s.past | .future => s.future | .pastScratch => s.pastScratch | .futureScratch => s.futureScratch
    | .positiveMarks => s.positiveMarks | .negativeMarks => s.negativeMarks

def config (l : Option Label) (r : Register) (s : Stacks) : TM2.Cfg Alphabet Label Register :=
  ⟨l, r, stores s⟩

def ready (l : Label) (s : Stacks) : Cfg := config (some l) clear s

def start {n : Nat} (signs : List Bool) (x y : Transcript n) : Cfg :=
  ready .loadPair { signs := signs, left := List.ofFn x, right := List.ofFn y }

def final (suffix : List Bool) (deltas : List Delta) (positive negative : List Bool) (result : Bool) : Cfg :=
  config none { clear with accepted := result }
    { signs := suffix, past := deltas, positiveMarks := positive, negativeMarks := negative }

def accepted (c : Cfg) : Bool := (show Register from c.var).accepted

def signTape (c : Cfg) : List Bool := c.stk .signs

def timeBound (n : Nat) : Nat := 2 * (n * (2 * n + 6)) + 5 * n + 7

end NPOracle.RankPairTM
