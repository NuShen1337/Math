import Theoretical.Tiling.TilingSignWordModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.TilingSignTM

open Turing TilingSignWord

inductive Stack where
  | pending | prior | scratch | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.pending, .prior, .scratch, .reversed, .output]
  (by intro k; cases k <;> simp)

inductive Pass where
  | reversePrior | emit | pad | restore
  deriving DecidableEq

instance : Fintype Pass := Fintype.ofList [.reversePrior, .emit, .pad, .restore]
  (by intro p; cases p <;> simp)

inductive Label where
  | row (negative : Bool)
  | field (negative : Bool) (current : Role) (pass : Pass)
  | rewind | reverseOutput
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .reversed | .output => Bool
  | _ => Role

structure Register where
  role : Option Role := none
  bit : Option Bool := none
  deriving Fintype

def clear : Register := {}

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def moveRole (src dst : Stack) (read : Alphabet src → Role) (write : Role → Alphabet dst)
    (loop : Label) (done : Code) : Code :=
  .pop src (fun r x => { r with role := x.map read })
    (.branch (fun r => r.role.isSome) (.push dst (fun r => write (r.role.getD .address)) (jump loop)) done)

/-- Write the lower triangle from the prior roles. Advance through the
diagonal and remaining columns by emitting zeros, restoring the suffix for
the next row. Rewind the roles once to write the negative plane. -/
def instructions : Label → Code
  | .row negative =>
    .pop .pending (fun r x => { r with role := x })
      (.branch (fun r => r.role.isSome) (.goto fun r => .field negative (r.role.getD .address) .reversePrior)
        (jump (if negative then .reverseOutput else .rewind)))
  | .field negative current .reversePrior =>
    moveRole .prior .scratch id id (.field negative current .reversePrior)
      (jump (.field negative current .emit))
  | .field negative current .emit =>
    .pop .scratch (fun r x => { r with role := x })
      (.branch (fun r => r.role.isSome)
        (.push .reversed (fun r => edge negative current (r.role.getD .address))
          (.push .prior (fun r => r.role.getD .address) (jump (.field negative current .emit))))
        (.push .reversed (fun _ => false) (jump (.field negative current .pad))))
  | .field negative current .pad =>
    .pop .pending (fun r x => { r with role := x })
      (.branch (fun r => r.role.isSome)
        (.push .reversed (fun _ => false)
          (.push .scratch (fun r => r.role.getD .address) (jump (.field negative current .pad))))
        (jump (.field negative current .restore)))
  | .field negative current .restore =>
    moveRole .scratch .pending id id (.field negative current .restore)
      (.push .prior (fun _ => current) (jump (.row negative)))
  | .rewind => moveRole .prior .pending id id .rewind (jump (.row true))
  | .reverseOutput =>
    .pop .reversed (fun r x => { r with bit := x })
      (.branch (fun r => r.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .reverseOutput))
        (.load (fun _ => clear) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .pending
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .row false
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Role)
  m := instructions

structure Tapes where
  pending : List Role := []
  prior : List Role := []
  scratch : List Role := []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg :=
  ⟨l, r, fun k => match k with
    | .pending => s.pending | .prior => s.prior | .scratch => s.scratch
    | .reversed => s.reversed | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) clear s

def final (word : List Role) : Cfg :=
  config none clear { prior := word.reverse, output := planes word }

def timeBound (q : Nat) : Nat := 10 * (q + 1) ^ 2

end NPOracle.GridTiling.TilingSignTM
