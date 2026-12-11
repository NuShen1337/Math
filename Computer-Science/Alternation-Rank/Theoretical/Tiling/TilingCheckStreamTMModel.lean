import Theoretical.Tiling.TilingLocalTestTMModel

namespace NPOracle.GridTiling.TilingCheckStreamTM

open Turing ThresholdEncoding

inductive Piece where
  | field (p : FormulaSpliceTM.Piece)
  | wire
  deriving DecidableEq, Fintype

inductive Stack where
  | tests | pattern | predicate (incoming : Bool) | savedWord | index | savedIndex | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .tests => TilingLocalTestTM.Test
  | .pattern => Piece
  | .index | .savedIndex => Unit
  | _ => Bool

inductive Label where
  | test | prepare (t : TilingLocalTestTM.Test) | read
  | copy (incoming : Bool) | restore (incoming : Bool)
  | wire | restoreIndex | finish
  deriving DecidableEq, Fintype

structure Register where
  test : Option TilingLocalTestTM.Test := none
  piece : Option Piece := none
  bit : Option Bool := none
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], tail => tail
  | b :: bs, tail => .push .reversed (fun _ => b) (emit bs tail)

def literals (bits : List Bool) : List Piece :=
  (bits.map FormulaSpliceTM.Piece.literal).map Piece.field

def template (t : TilingLocalTestTM.Test) : List Piece :=
  let body := t.pattern.map Piece.field
  literals (TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader) ++ [.wire] ++ body ++
    literals (TilingComparisonTM.pairHeader ++ TilingLegalTM.negTag) ++ [.wire] ++ literals TilingLegalTM.negTag ++ body

def loadPattern : List Piece → Code → Code
  | [], tail => tail
  | b :: bs, tail => loadPattern bs (.push .pattern (fun _ => b) tail)

def readBit (k : Stack) (h : Alphabet k = Bool) (yes no : Code) : Code :=
  .pop k (fun r b => { r with bit := b.map (cast h) }) (.branch (fun r => r.bit.isSome) yes no)

def readUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun r x => { r with bit := x.map fun _ => false }) (.branch (fun r => r.bit.isSome) yes no)

def isWire (r : Register) : Bool := r.piece == some .wire

def isLiteral (r : Register) : Bool :=
  match r.piece with
  | some (.field (.literal _)) => true
  | _ => false

def literalBit (r : Register) : Bool :=
  match r.piece with
  | some (.field (.literal b)) => b
  | _ => false

def readsField (r : Register) (f : FormulaSpliceTM.Field) : Bool := r.piece == some (.field (.copy f))

def instructions : Label → Code
  | .test =>
    .pop .tests (fun r x => { r with test := x }) (.branch (fun r => r.test.isSome)
      (.goto fun r => .prepare (r.test.getD (.literal false))) (jump .finish))
  | .prepare t => loadPattern (template t) (jump .read)
  | .read =>
    .pop .pattern (fun r x => { r with piece := x }) (.branch isLiteral
      (.push .reversed literalBit (jump .read))
      (.branch isWire (emit [false, true, false] (jump .wire))
        (.branch (fun r => readsField r .first) (jump (.copy true))
          (.branch (fun r => readsField r .second) (jump (.copy false))
            (.branch (fun r => readsField r .third) (jump .read)
              (.push .index (fun _ => ()) (jump .test)))))))
  | .copy inc =>
    readBit (.predicate inc) rfl
      (.push .reversed (fun r => r.bit.getD false) (.push .savedWord (fun r => r.bit.getD false) (jump (.copy inc))))
      (jump (.restore inc))
  | .restore inc =>
    readBit .savedWord rfl (.push (.predicate inc) (fun r => r.bit.getD false) (jump (.restore inc))) (jump .read)
  | .wire =>
    readUnit .index (.push .savedIndex (fun _ => ()) (emit [true] (jump .wire)))
      (emit [false] (jump .restoreIndex))
  | .restoreIndex =>
    readUnit .savedIndex (.push .index (fun _ => ()) (jump .restoreIndex)) (jump .read)
  | .finish =>
    readBit .reversed rfl (.push .output (fun r => r.bit.getD false) (jump .finish))
      (.load (fun _ => {}) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .tests
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .test
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype TilingLocalTestTM.Test)
  m := instructions

structure Tapes where
  tests : List TilingLocalTestTM.Test := []
  pattern : List Piece := []
  predicate : Bool → List Bool := fun _ => []
  savedWord : List Bool := []
  index : List Unit := []
  savedIndex : List Unit := []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg :=
  ⟨l, r, fun
    | .tests => s.tests
    | .pattern => s.pattern
    | .predicate inc => s.predicate inc
    | .savedWord => s.savedWord
    | .index => s.index
    | .savedIndex => s.savedIndex
    | .reversed => s.reversed
    | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) {} s

def Piece.bits (predicates : Bool → List Bool) (i : Nat) : Piece → List Bool
  | .wire => TilingFormulaEncoding.wire i
  | .field (.literal b) => [b]
  | .field (.copy .first) => predicates true
  | .field (.copy .second) => predicates false
  | .field (.copy .third) => []

def result (predicates : Bool → List Bool) : Nat → List TilingLocalTestTM.Test → List Bool
  | _, [] => []
  | i, t :: tests =>
    (template t).flatMap (Piece.bits predicates i) ++ result predicates (i+1) tests

def start (predicates : Bool → List Bool) (i : Nat) (tests : List TilingLocalTestTM.Test) : Cfg :=
  ready .test { tests, predicate := predicates, index := List.replicate i () }

def final (predicates : Bool → List Bool) (i : Nat) (tests : List TilingLocalTestTM.Test) : Cfg :=
  config none {} {
    predicate := predicates
    index := List.replicate (i + tests.length) ()
    output := result predicates i tests }

def timeBound (predicates : Bool → List Bool) (i : Nat) (tests : List TilingLocalTestTM.Test) : Nat :=
  300 * (tests.length + (result predicates i tests).length + 1)

def firstWire (w d : Nat) (m : Matching) : Nat :=
  w + w + 1 + Fintype.card (Feature w) + d + (matchingSlots m).val * (d*d)

def pairSlot (w d : Nat) (m : Matching) (j : Fin (d*d)) : Fin (Fintype.card (Check d)) :=
  (standardLayout w d).check (.inr (m, finProdFinEquiv.symm j))

end NPOracle.GridTiling.TilingCheckStreamTM

namespace NPOracle.GridTiling

def identitySlot (w d : Nat) (j : Fin d) : Fin (Fintype.card (Check d)) :=
  (standardLayout w d).check (.inl j)

end NPOracle.GridTiling
