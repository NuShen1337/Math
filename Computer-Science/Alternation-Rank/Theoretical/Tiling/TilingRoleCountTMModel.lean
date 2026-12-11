import Theoretical.Tiling.TilingRecordFrameTMModel
import Theoretical.Tiling.TilingSignWordModel

namespace NPOracle.GridTiling.TilingRoleCountTM

open Turing TilingSignWord

abbrev Count := TilingRecordFrameTM.Count

inductive Stack where
  | source | saved | count (k : Count)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .source | .saved => Role
  | .count _ => Unit

inductive Label where
  | scan | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.scan,.restore] (by intro k; cases k <;> simp)

abbrev Code := TM2.Stmt Alphabet Label (Option Role)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Role)

def field : Role → Option Count
  | .address => some .separator
  | .phase => none
  | .realMark | .key _ => some .features
  | .uniqueCheck | .pairCheck _ => some .checks

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def increment (code : Code) : Code :=
  .branch (fun r => (r.bind field) == some .separator) (.push (.count .separator) (fun _ => ()) code)
    (.branch (fun r => (r.bind field) == some .features) (.push (.count .features) (fun _ => ()) code)
      (.branch (fun r => (r.bind field) == some .checks) (.push (.count .checks) (fun _ => ()) code) code))

def instructions : Label → Code
  | .scan => .pop .source (fun _ x => x) (.branch Option.isSome
      (.push .saved (fun r => r.getD .phase) (increment (jump .scan))) (jump .restore))
  | .restore => .pop .saved (fun _ x => x) (.branch Option.isSome
      (.push .source (fun r => r.getD .phase) (jump .restore)) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .source
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := Option Role
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Role)
  m := instructions

structure Frame where
  source : List Role := []
  saved : List Role := []
  count : Count → List Unit := fun _ => []

def tapes (s : Frame) : (k : Stack) → List (Alphabet k)
  | .source => s.source
  | .saved => s.saved
  | .count k => s.count k

def config (l : Option Label) (s : Frame) : Cfg := ⟨l,none,tapes s⟩
def ready (l : Label) (s : Frame) : Cfg := config (some l) s
def start (roles : List Role) : Cfg := ready .scan { source := roles }

def arity (roles : List Role) (k : Count) : Nat := (roles.filter (fun r => field r == some k)).length

def final (roles : List Role) : Cfg := config none { source := roles, count := fun k => List.replicate (arity roles k) () }

def timeBound (q : Nat) : Nat := 2*(q+1)

end NPOracle.GridTiling.TilingRoleCountTM
