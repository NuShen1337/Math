import Theoretical.Tiling.TilingKeyAddressTMModel

namespace NPOracle.GridTiling.TilingKeyInputTM

open Turing

inductive Stack where
  | key (k : TilingKeyAddressTM.Stack)
  | position | saved
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .key k => TilingKeyAddressTM.Alphabet k
  | .position | .saved => Unit

inductive Label where
  | copyWidth (m : Matching) (column : Bool)
  | restoreWidth (m : Matching) (column : Bool)
  | copyPosition (m : Matching) (column : Bool)
  | restorePosition (m : Matching) (column : Bool)
  | key (l : TilingKeyAddressTM.Label)
  | done
  deriving DecidableEq, Fintype

abbrev Register := TilingKeyAddressTM.Register ⊕ Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def width : Stack := .key (.edge (.legal (.inl .width)))
def word : Stack := .key (.previous (.borrow .bound))
def base : Stack := .key (.previous (.borrow .index))
def cut : Stack := .key (.previous (.borrow .cut))
def wire : Stack := .key (.previous (.atom .index))

def phase : StackPhaseLink.Phase TilingKeyAddressTM.Alphabet TilingKeyAddressTM.Label TilingKeyAddressTM.Register
    Alphabet Label Register where
  slot := .key
  alphabet _ := rfl
  load := Sum.elim id fun _ => .inr (.inl none)
  save := .inl
  label := .key
  stop := .done

def jump (l : Label) : Code := .load (fun _ => .inr false) (.goto fun _ => l)
def readUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ x => .inr x.isSome) (.branch (Sum.elim (fun _ => false) id) yes no)

def instructions : Label → Code
  | .copyWidth m col =>
    readUnit width (.push .saved (fun _ => ()) (.push word (fun _ => false)
      (if col then .push base (fun _ => ()) (.push wire (fun _ => ()) (jump (.copyWidth m col)))
       else jump (.copyWidth m col)))) (jump (.restoreWidth m col))
  | .restoreWidth m col =>
    readUnit .saved (.push width (fun _ => ()) (jump (.restoreWidth m col))) (jump (.copyPosition m col))
  | .copyPosition m col =>
    readUnit .position (.push .saved (fun _ => ()) (.push cut (fun _ => ()) (.push wire (fun _ => ())
      (jump (.copyPosition m col))))) (jump (.restorePosition m col))
  | .restorePosition m col =>
    readUnit .saved (.push .position (fun _ => ()) (jump (.restorePosition m col)))
      (.push cut (fun _ => ())
        (.load (fun _ => .inl (.inr (.inl none))) (.goto fun _ =>
          .key (.edge (TilingKeyAddressTM.affected m col) (.head ⟨m, true⟩)))))
  | .key l => StackPhaseLink.code phase (TilingKeyAddressTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := width
  k₁ := .key (.splice .output)
  Γ := Alphabet
  Λ := Label
  main := .copyWidth (false, false) false
  σ := Register
  initialState := .inr false
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

def frame (c : TilingKeyAddressTM.Cfg) (position saved : List Unit) : Tapes
  | .key k => c.stk k
  | .position => position
  | .saved => saved

def initialKey {w : Nat} (m : Matching) (col : Bool) (words : TilingLegalTM.Bound → List Bool) : TilingKeyAddressTM.Cfg :=
  let previous : TilingPredecessorTM.Cfg :=
    ⟨none, .inl FormulaWireBlockTM.clear, TilingPredecessorTM.tapes
      (FormulaWireBlockTM.config none FormulaWireBlockTM.clear {})
      (FormulaWireBlockTM.start 0 [some true])⟩
  ⟨some (.edge (TilingKeyAddressTM.affected m col) (.head ⟨m, true⟩)), .inr (.inl none),
    TilingKeyAddressTM.tapes (TilingEdgeTM.start ⟨m, true⟩ w words) previous⟩

structure Prepared where
  width : List Unit
  position : List Unit
  saved : List Unit := []
  word : List Bool := []
  base : List Unit := []
  cut : List Unit := []
  wire : List Unit := []

def tapes (c : TilingKeyAddressTM.Cfg) (p : Prepared) : Tapes
  | .key (.edge (.legal (.inl .width))) => p.width
  | .key (.previous (.borrow .bound)) => p.word
  | .key (.previous (.borrow .index)) => p.base
  | .key (.previous (.borrow .cut)) => p.cut
  | .key (.previous (.atom .index)) => p.wire
  | .position => p.position
  | .saved => p.saved
  | .key k => c.stk k

def ready (l : Label) (c : TilingKeyAddressTM.Cfg) (p : Prepared) : Cfg := ⟨some l, .inr false, tapes c p⟩

def start {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ready (.copyWidth m col) (initialKey (w := w) m col words)
    ⟨List.replicate w (), List.replicate pos.val (), [], [], [], [], []⟩

def timeBound (w : Nat) : Nat := TilingKeyAddressTM.timeBound w + 4*(w+1)+1

end NPOracle.GridTiling.TilingKeyInputTM
