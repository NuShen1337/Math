import Theoretical.Tiling.TilingLegalTMModel
import Theoretical.Tiling.TilingFormulaEncodingModel

namespace NPOracle.GridTiling.TilingParityTM

open Turing ThresholdEncoding TilingFormulaEncoding

inductive Stack where
  | width | savedWidth | index | savedIndex | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.width, .savedWidth, .index, .savedIndex, .reversed, .output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .width | .savedWidth | .index | .savedIndex => Unit
  | .reversed | .output => Bool

inductive Label where
  | start (m : Matching)
  | index (m : Matching)
  | restoreWidth (m : Matching)
  | wire (phase second : Bool)
  | restoreIndex (phase : Bool)
  | finish
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], tail => tail
  | b :: bits, tail => .push .reversed (fun _ => b) (emit bits tail)

def readUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ x => x.map fun _ => true) (.branch Option.isSome yes no)

def initialBits : List Bool :=
  TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader ++ [false, true, false]

def middleBits (phase : Bool) : List Bool :=
  literal phase ++ TilingComparisonTM.pairHeader ++ TilingLegalTM.negTag ++ [false, true, false]

def finalBits (phase : Bool) : List Bool :=
  TilingLegalTM.negTag ++ literal phase

/-- Width is counted in unary. A row index advances once per coordinate bit,
and a column index advances twice. Both occurrences share the same counter. -/
def instructions : Label → Code
  | .start m =>
    .peek .width (fun _ x => x.map fun _ => true) (.branch Option.isSome
      (jump (.index m))
      (emit (parity 0 m) (jump .finish)))
  | .index m =>
    readUnit .width
      (.push .savedWidth (fun _ => ()) (.push .index (fun _ => ())
        (if m.1 then jump (.index m) else .push .index (fun _ => ()) (jump (.index m)))))
      (.pop .index (fun _ _ => none) (jump (.restoreWidth m)))
  | .restoreWidth m =>
    readUnit .savedWidth (.push .width (fun _ => ()) (jump (.restoreWidth m)))
      (emit initialBits (jump (.wire m.2 false)))
  | .wire phase false =>
    readUnit .index (.push .savedIndex (fun _ => ()) (emit [true] (jump (.wire phase false))))
      (emit [false] (jump (.restoreIndex phase)))
  | .restoreIndex phase =>
    readUnit .savedIndex (.push .index (fun _ => ()) (jump (.restoreIndex phase)))
      (emit (middleBits phase) (jump (.wire phase true)))
  | .wire phase true =>
    readUnit .index (emit [true] (jump (.wire phase true)))
      (emit (false :: finalBits phase) (jump .finish))
  | .finish =>
    .pop .reversed (fun _ x => x)
      (.branch Option.isSome (.push .output (Option.getD · false) (jump .finish)) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .reversed
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start (false, false)
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  width : List Unit := []
  savedWidth : List Unit := []
  index : List Unit := []
  savedIndex : List Unit := []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (s : Tapes) : Cfg :=
  ⟨l, none, fun k => match k with
    | .width => s.width
    | .savedWidth => s.savedWidth
    | .index => s.index
    | .savedIndex => s.savedIndex
    | .reversed => s.reversed
    | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

def start (w : Nat) (m : Matching) : Cfg := ready (.start m) { width := List.replicate w () }

def final (w : Nat) (m : Matching) : Cfg :=
  config none { width := List.replicate w (), output := parity w m }

def timeBound (w : Nat) : Nat := 100 * (w + 1)

end NPOracle.GridTiling.TilingParityTM
