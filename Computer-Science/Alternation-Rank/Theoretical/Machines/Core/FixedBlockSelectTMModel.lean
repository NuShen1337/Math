import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.FixedBlockSelectTM

open Turing

inductive Stack where
  | source | index | width | skipped | reverse | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source, .index, .width, .skipped, .reverse, .output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .index | .width | .skipped => Unit
  | _ => Bool

inductive Label where
  | choose | skip | reset | take | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.choose, .skip, .reset, .take, .restore]
  (by intro l; cases l <;> simp)

structure Register where
  bit : Option Bool := none
  found : Bool := false
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)
def marker (_ : Register) (u : Option Unit) : Register := { bit := some u.isSome }
def bit (_ : Register) (b : Option Bool) : Register := { bit := b }
def reject : Code := .load (fun _ => {}) .halt

def instructions : Label → Code
  | .choose => .pop .index marker (.branch (·.bit == some true) (jump .skip) (jump .take))
  | .skip => .pop .width marker
      (.branch (·.bit == some true)
        (.pop .source bit
          (.branch (·.bit.isSome) (.push .skipped (fun _ => ()) (jump .skip)) reject))
        (jump .reset))
  | .reset => .pop .skipped marker
      (.branch (·.bit == some true) (.push .width (fun _ => ()) (jump .reset)) (jump .choose))
  | .take => .pop .width marker
      (.branch (·.bit == some true)
        (.pop .source bit
          (.branch (·.bit.isSome) (.push .reverse (fun r => r.bit.getD false) (jump .take)) reject))
        (jump .restore))
  | .restore => .pop .reverse bit
      (.branch (·.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .restore))
        (.load (fun _ => { found := true }) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .choose
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  source : List Bool := []
  index : List Unit := []
  width : List Unit := []
  skipped : List Unit := []
  backward : List Bool := []
  output : List Bool := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg := ⟨l, r, fun
  | .source => s.source
  | .index => s.index
  | .width => s.width
  | .skipped => s.skipped
  | .reverse => s.backward
  | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) {} s
def start (source : List Bool) (width index : Nat) : Cfg := ready .choose
  { source := source, width := List.replicate width (), index := List.replicate index () }
def finish (out suffix : List Bool) : Cfg := config none { found := true } { source := suffix, output := out }

def timeBound (width index : Nat) : Nat := (index + 1) * (2 * width + 3)

end NPOracle.FixedBlockSelectTM
