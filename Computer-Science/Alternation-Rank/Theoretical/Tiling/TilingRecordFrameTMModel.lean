import Theoretical.Tiling.TilingLegalTMModel
import Theoretical.Tiling.TilingFormulaEncodingModel

namespace NPOracle.GridTiling.TilingRecordFrameTM

open Turing ThresholdEncoding

structure Row where
  legal : List Bool
  features : List Bool
  checks : List Bool

def formulaRows {w d : Nat} (T : Instance w d) : List Row :=
  (List.finRange d).map fun tile => ⟨TilingFormulaEncoding.legal T tile,
    (List.finRange (Fintype.card (Feature w))).flatMap (TilingFormulaEncoding.featureTests T),
    (List.finRange (Fintype.card (Check d))).flatMap (TilingFormulaEncoding.checkTests T tile)⟩

inductive Block where
  | legal | features | checks
  deriving DecidableEq

instance : Fintype Block := Fintype.ofList [.legal, .features, .checks] (by intro k; cases k <;> simp)

inductive Count where
  | separator | features | checks | tiles
  deriving DecidableEq

instance : Fintype Count := Fintype.ofList [.separator, .features, .checks, .tiles] (by intro k; cases k <;> simp)

inductive Stack where
  | pending | counter (c : Count) | saved | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .pending => Option Bool
  | .counter _ | .saved => Unit
  | .reversed | .output => Bool

inductive Label where
  | start | next | stream (b : Block) | count (c : Count) | restore (c : Count) | finish
  deriving DecidableEq, Fintype

abbrev Register := Option (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], tail => tail
  | b :: bits, tail => .push .reversed (fun _ => b) (emit bits tail)

def separatorHeader : List Bool :=
  TilingComparisonTM.pairHeader ++ TilingLegalTM.negTag ++ [false, true, false]

def featureHeader : List Bool := TilingComparisonTM.pairHeader ++ TilingComparisonTM.andHeader

def Block.next : Block → Code
  | .legal => emit separatorHeader (jump (.count .separator))
  | .features => emit TilingComparisonTM.andHeader (jump (.count .checks))
  | .checks => jump .next

def Count.next : Count → Code
  | .separator => emit featureHeader (jump (.count .features))
  | .features => jump (.stream .features)
  | .checks => jump (.stream .checks)
  | .tiles => jump .next

def readUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ x => x.map (fun _ => none)) (.branch Option.isSome yes no)

def instructions : Label → Code
  | .start => emit TilingComparisonTM.orHeader (jump (.count .tiles))
  | .next =>
    .peek .pending (fun _ x => x) (.branch Option.isSome
      (emit TilingComparisonTM.pairHeader (jump (.stream .legal))) (jump .finish))
  | .stream block =>
    .pop .pending (fun _ x => x) (.branch (fun r => r.join.isSome)
      (.push .reversed (fun r => r.join.getD false) (jump (.stream block))) block.next)
  | .count c =>
    readUnit (.counter c) (.push .saved (fun _ => ()) (emit [true] (jump (.count c))))
      (emit [false] (jump (.restore c)))
  | .restore c =>
    readUnit .saved (.push (.counter c) (fun _ => ()) (jump (.restore c))) c.next
  | .finish =>
    .pop .reversed (fun _ x => x.map some) (.branch Option.isSome
      (.push .output (fun r => r.join.getD false) (jump .finish)) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .pending
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := instructions

structure Tapes where
  pending : List (Option Bool) := []
  counter : Count → List Unit := fun _ => []
  saved : List Unit := []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (s : Tapes) : Cfg :=
  ⟨l, none, fun
    | .pending => s.pending
    | .counter c => s.counter c
    | .saved => s.saved
    | .reversed => s.reversed
    | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

def markBlock (xs : List Bool) : List (Option Bool) := xs.map some ++ [none]

def Row.marked (r : Row) : List (Option Bool) := markBlock r.legal ++ markBlock r.features ++ markBlock r.checks

def Row.frame (sep f c : Nat) (r : Row) : List Bool :=
  TilingComparisonTM.pairHeader ++ r.legal ++ separatorHeader ++ unary sep ++ featureHeader ++
    unary f ++ r.features ++ TilingComparisonTM.andHeader ++ unary c ++ r.checks

def packed (sep f c : Nat) (rows : List Row) : List Bool :=
  TilingComparisonTM.orHeader ++ unary rows.length ++ rows.flatMap (Row.frame sep f c)

def counters (sep f c d : Nat) : Count → List Unit
  | .separator => List.replicate sep ()
  | .features => List.replicate f ()
  | .checks => List.replicate c ()
  | .tiles => List.replicate d ()

def start (sep f c : Nat) (rows : List Row) : Cfg :=
  ready .start { pending := rows.flatMap Row.marked, counter := counters sep f c rows.length }

def final (sep f c : Nat) (rows : List Row) : Cfg :=
  config none { counter := counters sep f c rows.length, output := packed sep f c rows }

def timeBound (sep f c : Nat) (rows : List Row) : Nat := 8 * ((packed sep f c rows).length + 1)

end NPOracle.GridTiling.TilingRecordFrameTM
