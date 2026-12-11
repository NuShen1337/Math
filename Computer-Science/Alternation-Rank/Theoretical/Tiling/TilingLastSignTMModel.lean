import Theoretical.Tiling.TilingActualFieldsModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.TilingLastSignTM

open Turing

inductive Stack where
  | width | left | right | scratch | source | reverse
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.width,.left,.right,.scratch,.source,.reverse]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .source | .reverse => Bool
  | _ => Unit

inductive Label where
  | count | row (negative : Bool) | col (negative : Bool) | extra (negative : Bool)
  | restore (negative last : Bool)
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def rowSlot (negative : Bool) : Stack := if negative then .right else .left

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def emit (bit : Bool) (next : Code) : Code := .push .reverse (fun _ => bit) next

def popUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ v => some v.isSome) (.branch (fun r => r == some true) yes no)

/-- Copy both original square planes, inserting the unused final column
and the edge row for the new last query. The stack `reverse` holds the
output in reverse order, ready for the final word assembly. -/
def instructions : Label → Code
  | .count => popUnit .width
      (.push .left (fun _ => ()) (.push .right (fun _ => ())
        (.push .scratch (fun _ => ()) (jump .count))))
      (jump (.restore false false))
  | .row negative => popUnit (rowSlot negative) (jump (.col negative)) (jump (.extra negative))
  | .col negative => popUnit .width
      (.pop .source (fun _ b => b)
        (.push .reverse (Option.getD · false) (.push .scratch (fun _ => ()) (jump (.col negative)))))
      (emit false (jump (.restore negative false)))
  | .extra negative => popUnit .width
      (.push .scratch (fun _ => ()) (emit true (jump (.extra negative))))
      (emit false (jump (.restore negative true)))
  | .restore negative last => popUnit .scratch
      (.push .width (fun _ => ()) (jump (.restore negative last)))
      (if last then
        if negative then .load (fun _ => none) .halt else jump (.row true)
        else jump (.row negative))

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .reverse
  Γ := Alphabet
  Λ := Label
  main := .count
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  width : List Unit := []
  rows : Bool → List Unit := fun _ => []
  scratch : List Unit := []
  source : List Bool := []
  reverse : List Bool := []

def config (l : Option Label) (s : Tapes) : Cfg := ⟨l,none,fun
  | .width => s.width
  | .left => s.rows false
  | .right => s.rows true
  | .scratch => s.scratch
  | .source => s.source
  | .reverse => s.reverse⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

end NPOracle.GridTiling.TilingLastSignTM
