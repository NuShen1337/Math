import Theoretical.Tiling.TilingTileCounterRecipeModel
import Theoretical.Tiling.TilingRuleInputTMModel

namespace NPOracle.GridTiling.TilingFieldPreparationTM

open Turing TilingTileSeedRecipe

inductive Stack where
  | word (source : WordSource)
  | basis (term : CounterTerm)
  | sideLittle | widthBits | cornerCount | cornerFlag | savedWord | savedCount
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .basis _ | .cornerCount | .savedCount => Unit
  | _ => Bool

inductive Label where
  | start | width (first : Bool) | side | square | restore | afterCount | copyCount (l : StackCopyTM.Label) | finish
  deriving DecidableEq, Fintype

abbrev Register := Option Bool ⊕ Option Unit
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def readBool : Register → Option Bool := Sum.elim id fun _ => none
def readUnit : Register → Option Unit := Sum.elim (fun _ => none) id
def jump (l : Label) : Code := .load (fun _ => .inl none) (.goto fun _ => l)

def countSlot : StackCopyTM.Stack → Stack
  | .source => .basis .tiles
  | .scratch => .savedCount
  | .target => .basis (.half .after)

def countPhase : StackPhaseLink.Phase (StackCopyTM.Alphabet Unit) StackCopyTM.Label (Option Unit) Alphabet Label Register where
  slot := countSlot
  alphabet k := by cases k <;> rfl
  load := readUnit
  save := .inr
  label := .copyCount
  stop := .finish

def instructions : Label → Code
  | .start => .peek .cornerCount (fun _ x => .inr x)
      (.push .cornerFlag (fun r => (readUnit r).isNone)
        (.push (.basis .one) (fun _ => ()) (jump (.width true))))
  | .width first => .pop .widthBits (fun _ x => .inl x) (.branch (fun r => (readBool r).isSome)
      (.push (.word (.bound .one)) (fun _ => first)
        (.push (.basis .width) (fun _ => ()) (jump (.width false)))) (jump .side))
  | .side => .pop .sideLittle (fun _ x => .inl x) (.branch (fun r => (readBool r).isSome)
      (.push (.word (.bound .side)) (fun r => (readBool r).getD false) (jump .side)) (jump .square))
  | .square => .pop (.word (.rule false)) (fun _ x => .inl x) (.branch (fun r => (readBool r).isSome)
      (.push .savedWord (fun r => (readBool r).getD false) (.push (.basis .square) (fun _ => ()) (jump .square)))
      (jump .restore))
  | .restore => .pop .savedWord (fun _ x => .inl x) (.branch (fun r => (readBool r).isSome)
      (.push (.word (.rule false)) (fun r => (readBool r).getD false) (jump .restore)) (jump .afterCount))
  | .afterCount => .pop (.basis .tiles) (fun _ _ => .inr none) (.goto fun _ => .copyCount .save)
  | .copyCount l => StackPhaseLink.code countPhase (StackCopyTM.instructions l)
  | .finish => .push (.basis .tiles) (fun _ => ()) (.load (fun _ => .inl none) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .sideLittle
  k₁ := .word (.bound .side)
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Register
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Frame where
  words : WordSource → List Bool := fun _ => []
  basis : CounterTerm → List Unit := fun _ => []
  sideLittle : List Bool := []
  widthBits : List Bool := []
  cornerCount : List Unit := []
  cornerFlag : List Bool := []
  savedWord : List Bool := []
  savedCount : List Unit := []

def tapes (s : Frame) : Tapes
  | .word b => s.words b
  | .basis k => s.basis k
  | .sideLittle => s.sideLittle
  | .widthBits => s.widthBits
  | .cornerCount => s.cornerCount
  | .cornerFlag => s.cornerFlag
  | .savedWord => s.savedWord
  | .savedCount => s.savedCount

def config (l : Option Label) (r : Register) (s : Frame) : Cfg := ⟨l,r,tapes s⟩
def ready (l : Label) (s : Frame) : Cfg := config (some l) (.inl none) s

def inputFrame (f : TilingInputTM.Fields) : Frame where
  words
    | .bound .previous => (TilingSideTM.final f.side).stk .predecessor
    | .rule false => f.rules.take (f.tiles*f.tiles)
    | .rule true => f.rules.drop (f.tiles*f.tiles)
    | _ => []
  basis
    | .tiles => List.replicate f.tiles ()
    | _ => []
  sideLittle := (TilingSideTM.final f.side).stk .side
  widthBits := (TilingSideTM.final f.side).stk .width
  cornerCount := List.replicate f.corner ()

def start (f : TilingInputTM.Fields) : Cfg := ready .start (inputFrame f)

def oneWord (w : Nat) : List Bool := match w with | 0 => [] | n+1 => List.replicate n false ++ [true]

def finalFrame (f : TilingInputTM.Fields) : Frame where
  words
    | .bound .side => ((TilingSideTM.final f.side).stk .side).reverse
    | .bound .previous => (TilingSideTM.final f.side).stk .predecessor
    | .bound .one => oneWord (ThresholdEncoding.readNat f.side).size
    | .rule false => f.rules.take (f.tiles*f.tiles)
    | .rule true => f.rules.drop (f.tiles*f.tiles)
  basis
    | .one => [()]
    | .width => List.replicate (ThresholdEncoding.readNat f.side).size ()
    | .tiles => List.replicate f.tiles ()
    | .square => List.replicate (f.tiles*f.tiles) ()
    | .half .before => []
    | .half .after => List.replicate (f.tiles-1) ()
  cornerCount := List.replicate f.corner ()
  cornerFlag := [f.corner == 0]

def final (f : TilingInputTM.Fields) : Cfg := config none (.inl none) (finalFrame f)

def clock (w d : Nat) : Nat := 2*w+2*d*d+2*d+8

end NPOracle.GridTiling.TilingFieldPreparationTM
