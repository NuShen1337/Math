import Theoretical.Tiling.TilingSignWordModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.TilingRoleTM

open Turing TilingSignWord

inductive Stack where
  | count (tiles : Bool) | scratch | rows | reversed | output | queries
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .reversed | .output => Role
  | _ => Unit

inductive Block where
  | clock (second : Bool)
  | key (m : Matching) (second : Bool)
  | uniqueCheck
  | pairCheck (m : Matching)
  | countRows (m : Matching)
  deriving DecidableEq, Fintype

def Block.tiles : Block → Bool
  | .uniqueCheck | .pairCheck _ | .countRows _ => true
  | _ => false

def Block.role : Block → Option Role
  | .clock _ => some .address
  | .key m _ => some (.key m)
  | .uniqueCheck => some .uniqueCheck
  | .pairCheck m => some (.pairCheck m)
  | .countRows _ => none

inductive Label where
  | scan (block : Block) | restore (block : Block)
  | phase | markKey (m : Matching)
  | row (m : Matching)
  | finish
  deriving DecidableEq, Fintype

def nextMatch : Matching → Option Matching
  | (false, false) => some (false, true)
  | (false, true) => some (true, false)
  | (true, false) => some (true, true)
  | (true, true) => none

def Block.next : Block → Label
  | .clock false => .scan (.clock true)
  | .clock true => .phase
  | .key m false => .scan (.key m true)
  | .key m true => (nextMatch m).elim (.scan .uniqueCheck) Label.markKey
  | .uniqueCheck => .scan (.countRows (false, false))
  | .pairCheck m => .row m
  | .countRows m => .row m

structure Register where
  present : Bool := false
  role : Option Role := none
  deriving Fintype

def clear : Register := {}

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def pop (k : Stack) (nonempty empty : Code) : Code :=
  .pop k (fun r x => { r with present := x.isSome }) (.branch (fun r => r.present) nonempty empty)

/-- The two unary counters are preserved. A pair-check block scans the tile
counter once for each token in a second copy of that counter. -/
def instructions : Label → Code
  | .scan b =>
    let deposit := match b.role with
      | some role => .push .reversed (fun _ => role) (jump (.scan b))
      | none => .push .rows (fun _ => ()) (jump (.scan b))
    pop (.count b.tiles) (.push .scratch (fun _ => ()) deposit)
      (jump (.restore b))
  | .restore b =>
    pop .scratch (.push (.count b.tiles) (fun _ => ()) (jump (.restore b))) (jump b.next)
  | .phase =>
    .push .reversed (fun _ => .phase) (.push .reversed (fun _ => .realMark) (jump (.markKey (false, false))))
  | .markKey m => .push .reversed (fun _ => .key m) (jump (.scan (.key m false)))
  | .row m => pop .rows (jump (.scan (.pairCheck m)))
    (jump ((nextMatch m).elim .finish (fun group => .scan (.countRows group))))
  | .finish =>
    .pop .reversed (fun r x => { r with role := x })
      (.branch (fun r => r.role.isSome)
        (.push .output (fun r => r.role.getD .address) (.push .queries (fun _ => ()) (jump .finish)))
        (.load (fun _ => clear) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .count false
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan (.clock false)
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

structure Tapes where
  counts : Bool → List Unit := fun _ => []
  scratch : List Unit := []
  rows : List Unit := []
  reversed : List Role := []
  output : List Role := []
  queries : List Unit := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg :=
  ⟨l, r, fun k => match k with
    | .count c => s.counts c | .scratch => s.scratch | .rows => s.rows
    | .reversed => s.reversed | .output => s.output | .queries => s.queries⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) clear s

def base (w d : Nat) : Tapes :=
  { counts := fun t => List.replicate (if t then d else w) () }

def start (w d : Nat) : Cfg := ready (.scan (.clock false)) (base w d)

def final (w d : Nat) : Cfg :=
  config none clear { base w d with
    output := roleBlocks w d, queries := List.replicate (roleBlocks w d).length () }

def timeBound (w d : Nat) : Nat := 48 * (w + d + 1) ^ 2

end NPOracle.GridTiling.TilingRoleTM
