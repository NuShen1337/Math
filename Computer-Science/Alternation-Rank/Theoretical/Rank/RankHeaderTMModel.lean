import Theoretical.Rank.ActualRankEncodingModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.RankHeaderTM

open Turing

structure Header where
  queries : Nat
  signs : List Bool
  circuits : List Bool
  deriving DecidableEq

/-- The two square sign tables precede all circuit fields. Preserve the
original table bits, including padding on and above the diagonal. -/
def readHeader (bits : List Bool) : Option Header := do
  let (n, rest) ← ThresholdEncoding.readUnary bits
  let size := 2 * (n * n)
  if size ≤ rest.length then
    some ⟨n, rest.take size, rest.drop size⟩
  else none

inductive Stack where
  | source | width | positiveRows | negativeRows | scratch | reversed | signs
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.source, .width, .positiveRows, .negativeRows, .scratch, .reversed, .signs]
  (by intro k; cases k <;> simp)

inductive Label where
  | queries
  | row (negative : Bool)
  | column (negative : Bool)
  | restore (negative : Bool)
  | reverse
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .source | .reversed | .signs => Bool
  | _ => Unit

structure Register where
  bit : Option Bool := none
  marked : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def reject : Code := .load (fun _ => clear) .halt

def scanRow (negative : Bool) (k : Stack) : Code :=
  .pop k (fun r u => { r with marked := u.isSome })
    (.branch (fun r => r.marked) (jump (.column negative))
      (jump (if negative then .reverse else .row true)))

/-- Keep a unary width and two row counters. Each row consumes one width
counter, then restores it for the next row using the scratch stack. The
last pass reverses the collected sign bits into their original order. -/
def instructions : Label → Code
  | .queries =>
    .pop .source (fun r b => { r with bit := b })
      (.branch (fun r => r.bit == some true)
        (.push .width (fun _ => ())
          (.push .positiveRows (fun _ => ()) (.push .negativeRows (fun _ => ()) (jump .queries))))
        (.branch (fun r => r.bit == some false) (jump (.row false)) reject))
  | .row false => scanRow false .positiveRows
  | .row true => scanRow true .negativeRows
  | .column negative =>
    .pop .width (fun r u => { r with marked := u.isSome })
      (.branch (fun r => r.marked)
        (.pop .source (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome)
            (.push .reversed (fun r => r.bit.getD false)
              (.push .scratch (fun _ => ()) (jump (.column negative)))) reject))
        (jump (.restore negative)))
  | .restore negative =>
    .pop .scratch (fun r u => { r with marked := u.isSome })
      (.branch (fun r => r.marked) (.push .width (fun _ => ()) (jump (.restore negative)))
        (jump (.row negative)))
  | .reverse =>
    .pop .reversed (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .signs (fun r => r.bit.getD false) (jump .reverse))
        (.load (fun _ => { clear with accepted := true }) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .signs
  Γ := Alphabet
  Λ := Label
  main := .queries
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  source : List Bool := []
  width : List Unit := []
  positiveRows : List Unit := []
  negativeRows : List Unit := []
  scratch : List Unit := []
  reversed : List Bool := []
  signs : List Bool := []

def config (l : Option Label) (r : Register) (s : Stacks) : Cfg :=
  ⟨l, r, fun k => match k with
    | .source => s.source | .width => s.width
    | .positiveRows => s.positiveRows | .negativeRows => s.negativeRows
    | .scratch => s.scratch | .reversed => s.reversed | .signs => s.signs⟩

def ready (l : Label) (s : Stacks) : Cfg := config (some l) clear s

def result (c : Cfg) : Option Header :=
  if (show Register from c.var).accepted then
    some ⟨(c.stk Stack.width).length, c.stk Stack.signs, c.stk Stack.source⟩
  else none

def headerFinal (h : Header) : Cfg :=
  config none { clear with accepted := true }
    { source := h.circuits, width := List.replicate h.queries (), signs := h.signs }

def headerTime (n : Nat) : Nat := n + 1 + (n * (2 * n + 3) + 1) * 2 + (2 * (n * n) + 1)

def tablesStart (n : Nat) (bits : List Bool) : Cfg :=
  let counter := List.replicate n ()
  ready (.row false) { source := bits, width := counter, positiveRows := counter, negativeRows := counter }

def tablesTime (n : Nat) : Nat := (n * (2 * n + 3) + 1) * 2 + (2 * (n * n) + 1)

def readTables (n : Nat) (bits : List Bool) : Option Header :=
  let size := 2 * (n * n)
  if size ≤ bits.length then some ⟨n, bits.take size, bits.drop size⟩ else none

def readWithHeader (bits : List Bool) : Option ActualRankEncoding.Instance := do
  let h ← readHeader bits
  let n := h.queries
  let signs := ThresholdEncoding.readSigns n h.signs
  let (circuits, afterLocals) ← ActualRankEncoding.readFields
    (fun i : Fin n => ActualRankEncoding.readCircuit i.val) h.circuits
  let (out, thresholdBits) ← ActualRankEncoding.readCircuit n afterLocals
  pure ⟨n, signs, circuits, out, ThresholdEncoding.readNat thresholdBits⟩

end NPOracle.RankHeaderTM
