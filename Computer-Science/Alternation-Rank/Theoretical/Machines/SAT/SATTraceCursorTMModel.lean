import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.SATTraceCursorTM

open Turing

inductive Stack where
  | trace | witnesses | before | backup | history | width | used | backward | candidate
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.trace, .witnesses, .before, .backup, .history, .width, .used, .backward, .candidate]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .width | .used => Unit
  | _ => Bool

inductive Label where
  | claim | copyHistory | restoreBefore | take | restoreCandidate
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.claim, .copyHistory, .restoreBefore, .take, .restoreCandidate]
  (by intro k; cases k <;> simp)

structure Register where
  claim : Option Bool := none
  bit : Option Bool := none
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def next (l : Label) : Code := .load (fun r => { r with bit := none }) (.goto fun _ => l)
def readBit (r : Register) (b : Option Bool) : Register := { r with bit := b }
def reject : Code := .load (fun _ => {}) .halt

def instructions : Label → Code
  | .claim => .pop .trace (fun _ b => { claim := b })
      (.branch (·.claim.isSome) (next .copyHistory) reject)
  | .copyHistory => .pop .before readBit
      (.branch (·.bit.isSome)
        (.push .history (·.bit.getD false) (.push .backup (·.bit.getD false) (next .copyHistory))) (next .restoreBefore))
  | .restoreBefore => .pop .backup readBit
      (.branch (·.bit.isSome) (.push .before (·.bit.getD false) (next .restoreBefore))
        (.push .before (·.claim.getD false) (next .take)))
  | .take => .pop .width (fun r u => readBit r (some u.isSome))
      (.branch (·.bit == some true)
        (.pop .witnesses readBit
          (.branch (·.bit.isSome)
            (.push .backward (·.bit.getD false) (.push .used (fun _ => ()) (next .take))) reject))
        (next .restoreCandidate))
  | .restoreCandidate => .pop .backward readBit
      (.branch (·.bit.isSome)
        (.pop .used (fun r _ => r) (.push .width (fun _ => ()) (.push .candidate (·.bit.getD false) (next .restoreCandidate))))
        (.load (fun r => { r with bit := none }) .halt))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .trace
  k₁ := .history
  main := .claim
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  trace : List Bool := []
  witnesses : List Bool := []
  before : List Bool := []
  backup : List Bool := []
  history : List Bool := []
  width : List Unit := []
  used : List Unit := []
  backward : List Bool := []
  candidate : List Bool := []

def config (l : Option Label) (claim : Option Bool) (t : Tapes) : Cfg := ⟨l, { claim := claim }, fun
  | .trace => t.trace
  | .witnesses => t.witnesses
  | .before => t.before
  | .backup => t.backup
  | .history => t.history
  | .width => t.width
  | .used => t.used
  | .backward => t.backward
  | .candidate => t.candidate⟩

def start (trace witnesses before : List Bool) (width : Nat) : Cfg := config (some .claim) none
  { trace := trace, witnesses := witnesses, before := before.reverse, width := List.replicate width () }

def final (claim : Bool) (traceTail witnessTail before bits : List Bool) : Cfg := config none (some claim)
  { trace := traceTail, witnesses := witnessTail, before := claim :: before.reverse, history := before,
    width := List.replicate bits.length (), candidate := bits }

def timeBound (history width : Nat) : Nat := 2 * history + 2 * width + 5

end NPOracle.SATTraceCursorTM
