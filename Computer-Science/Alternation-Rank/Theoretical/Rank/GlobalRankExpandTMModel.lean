import Theoretical.Rank.GlobalRankEncodingModel

namespace NPOracle.GlobalRankExpandTM

open Turing

inductive Stack where
  | header (stack : RankHeaderTM.Stack) | remaining | arity | backward
  deriving DecidableEq, Fintype

inductive Label where
  | header (label : RankHeaderTM.Label) | afterHeader | copyWidth | copySigns
  | nextLocal | copyArity | restoreArity | writeOut
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .header k => RankHeaderTM.Alphabet k
  | .remaining | .arity => Unit
  | .backward => Bool

structure Register where
  header : RankHeaderTM.Register := RankHeaderTM.clear
  bit : Option Bool := none
  marked : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def liftHeader : RankHeaderTM.Code → Code
  | .push k f q => .push (.header k) (fun r => f r.header) (liftHeader q)
  | .peek k f q => .peek (.header k) (fun r v => { r with header := f r.header v }) (liftHeader q)
  | .pop k f q => .pop (.header k) (fun r v => { r with header := f r.header v }) (liftHeader q)
  | .load f q => .load (fun r => { r with header := f r.header }) (liftHeader q)
  | .branch f p q => .branch (fun r => f r.header) (liftHeader p) (liftHeader q)
  | .goto f => .goto fun r => .header (f r.header)
  | .halt => .goto fun _ => .afterHeader

def popPresent (k : Stack) (yes no : Code) : Code :=
  .pop k (fun r a => { r with marked := a.isSome }) (.branch (fun r => r.marked) yes no)

def emit : List Bool → Code → Code
  | [], q => q
  | b :: rest, q => .push .backward (fun _ => b) (emit rest q)

/-- Reconstruct the header, add one constant-true field for each vertex,
and prepend those bits to the original output circuit and threshold. -/
def instructions : Label → Code
  | .header l => liftHeader (RankHeaderTM.instructions l)
  | .afterHeader => .branch (fun r => r.header.accepted) (jump .copyWidth) (.load (fun _ => clear) .halt)
  | .copyWidth => popPresent (.header .width)
      (.push .remaining (fun _ => ()) (emit [true] (jump .copyWidth)))
      (emit [false] (jump .copySigns))
  | .copySigns => .pop (.header .signs) (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .backward (fun r => r.bit.getD false) (jump .copySigns))
        (jump .nextLocal))
  | .nextLocal => popPresent .remaining (emit [true, false] (jump .copyArity)) (jump .writeOut)
  | .copyArity => popPresent .arity
      (.push (.header .scratch) (fun _ => ()) (emit [true] (jump .copyArity)))
      (emit [false, false, false, true] (jump .restoreArity))
  | .restoreArity => popPresent (.header .scratch) (.push .arity (fun _ => ()) (jump .restoreArity))
      (.push .arity (fun _ => ()) (jump .nextLocal))
  | .writeOut => .pop .backward (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push (.header .source) (fun r => r.bit.getD false) (jump .writeOut))
        (.load (fun _ => { clear with accepted := true }) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .header .source
  k₁ := .header .source
  Γ := Alphabet
  Λ := Label
  main := .header .queries
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Work where
  remaining : List Unit := []
  arity : List Unit := []
  backward : List Bool := []

def stores (work : Work) (h : (k : RankHeaderTM.Stack) → List (RankHeaderTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .remaining => work.remaining
  | .arity => work.arity
  | .backward => work.backward
  | .header k => h k

def config (l : Option Label) (r : Register) (work : Work)
    (h : (k : RankHeaderTM.Stack) → List (RankHeaderTM.Alphabet k)) : Cfg :=
  ⟨l, r, stores work h⟩

def ready (l : Label) (work : Work) (header : RankHeaderTM.Stacks) : Cfg :=
  config (some l) clear work (RankHeaderTM.ready .queries header).stk

def final (h : RankHeaderTM.Header) : Cfg :=
  config none { clear with accepted := true } { arity := List.replicate h.queries () }
    (RankHeaderTM.ready .queries { source := GlobalRankEncoding.expandedHeader h }).stk

def result (c : Cfg) : List Bool := if c.var.accepted then c.stk (.header .source) else []

def timeBound (L : Nat) : Nat := 32 * (L + 1) ^ 2

end NPOracle.GlobalRankExpandTM
