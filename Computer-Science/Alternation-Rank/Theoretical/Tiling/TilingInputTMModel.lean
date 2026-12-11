import Theoretical.Tiling.TilingInputModel

namespace NPOracle.GridTiling.TilingInputTM

open Turing

/-- Keep the binary side field in its original representation so the
reduction generator never scans a tape of length equal to its value. -/
structure Fields where
  tiles : Nat
  corner : Nat
  rules : List Bool
  side : List Bool
  deriving DecidableEq

def read (bits : List Bool) : Option Fields := do
  let (tiles, rest) ← ThresholdEncoding.readUnary bits
  let (corner, rows) ← ThresholdEncoding.readUnary rest
  let size := 2 * (tiles * tiles)
  if corner < tiles ∧ size ≤ rows.length then
    some ⟨tiles, corner, rows.take size, rows.drop size⟩
  else none

def Fields.toInput (f : Fields) : Option TilingInput :=
  if h : f.corner < f.tiles then
    some ⟨f.tiles, ThresholdEncoding.readNat f.side, ⟨f.corner, h⟩,
      ThresholdEncoding.readTable f.rules, ThresholdEncoding.readTable (f.rules.drop (f.tiles * f.tiles))⟩
  else none

inductive Stack where
  | header (k : RankHeaderTM.Stack) | corner | limit
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .header k => RankHeaderTM.Alphabet k
  | .corner | .limit => Unit

inductive Label where
  | tiles | corner | header (l : RankHeaderTM.Label) | afterTables
  deriving DecidableEq, Fintype

structure Register where
  header : RankHeaderTM.Register := RankHeaderTM.clear
  bit : Option Bool := none
  hasLimit : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def reject : Code := .load (fun _ => clear) .halt

def liftTableCode : RankHeaderTM.Code → Code
  | .push k f rest => .push (.header k) (fun r => f r.header) (liftTableCode rest)
  | .peek k f rest => .peek (.header k) (fun r a => { r with header := f r.header a }) (liftTableCode rest)
  | .pop k f rest => .pop (.header k) (fun r a => { r with header := f r.header a }) (liftTableCode rest)
  | .load f rest => .load (fun r => { r with header := f r.header }) (liftTableCode rest)
  | .branch f yes no => .branch (fun r => f r.header) (liftTableCode yes) (liftTableCode no)
  | .goto f => .goto fun r => .header (f r.header)
  | .halt => .goto fun _ => .afterTables

def instructions : Label → Code
  | .tiles =>
    .pop (.header .source) (fun r bit => { r with bit })
      (.branch (fun r => r.bit == some true)
        (.push (.header .width) (fun _ => ())
          (.push (.header .positiveRows) (fun _ => ())
            (.push (.header .negativeRows) (fun _ => ())
              (.push .limit (fun _ => ()) (jump .tiles)))))
        (.branch (fun r => r.bit == some false) (jump .corner) reject))
  | .corner =>
    .pop (.header .source) (fun r bit => { r with bit })
      (.peek .limit (fun r token => { r with hasLimit := token.isSome })
        (.branch (fun r => r.hasLimit)
          (.branch (fun r => r.bit == some true)
            (.pop .limit (fun r _ => r) (.push .corner (fun _ => ()) (jump .corner)))
            (.branch (fun r => r.bit == some false) (jump (.header (.row false))) reject))
          reject))
  | .header l => liftTableCode (RankHeaderTM.instructions l)
  | .afterTables => .load (fun r => { clear with accepted := r.header.accepted }) .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .header .source
  k₁ := .header .source
  Γ := Alphabet
  Λ := Label
  main := .tiles
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Work where
  corner : List Unit := []
  limit : List Unit := []

def stores (work : Work) (h : (k : RankHeaderTM.Stack) → List (RankHeaderTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .corner => work.corner
  | .limit => work.limit
  | .header k => h k

def config (l : Option Label) (r : Register) (work : Work)
    (h : (k : RankHeaderTM.Stack) → List (RankHeaderTM.Alphabet k)) : Cfg :=
  ⟨l, r, stores work h⟩

def ready (l : Label) (work : Work) (h : RankHeaderTM.Stacks) : Cfg :=
  config (some l) clear work (RankHeaderTM.ready .queries h).stk

def result (c : Cfg) : Option Fields :=
  if c.var.accepted then some ⟨(c.stk (.header .width)).length, (c.stk .corner).length,
    c.stk (.header .signs), c.stk (.header .source)⟩
  else none

def final (f : Fields) : Cfg :=
  config none { clear with accepted := true }
    ⟨List.replicate f.corner (), List.replicate (f.tiles - f.corner) ()⟩
    (RankHeaderTM.headerFinal ⟨f.tiles, f.rules, f.side⟩).stk

def timeBound (L : Nat) : Nat := 8 * (L + 1)

end NPOracle.GridTiling.TilingInputTM
