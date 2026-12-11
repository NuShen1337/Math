import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Tiling.TilingSideTMModel
import Theoretical.Tiling.TilingLegalTMModel

namespace NPOracle.GridTiling.TilingLegalCompilerTM

open Turing

inductive Stack where
  | input | scratch
  | arithmetic (k : TilingSideTM.Stack)
  | legal (k : TilingLegalTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .input | .scratch => Bool
  | .arithmetic k => TilingSideTM.Alphabet k
  | .legal k => TilingLegalTM.Alphabet k

inductive Pass where
  | input | inputReverse | side | previous | previousReverse
  deriving DecidableEq

instance : Fintype Pass := Fintype.ofList [.input, .inputReverse, .side, .previous, .previousReverse]
  (by intro k; cases k <;> simp)

inductive Label where
  | start | move (p : Pass) | enterArithmetic | afterArithmetic
  | arithmetic (l : TilingSideTM.Label) | legal (l : TilingLegalTM.Label)
  | widthFirst | widthRest | done
  deriving DecidableEq, Fintype

abbrev Register := TilingSideTM.Register ⊕ Option Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def arithmeticPhase : StackPhaseLink.Phase TilingSideTM.Alphabet TilingSideTM.Label TilingSideTM.Register
    Alphabet Label Register where
  slot := .arithmetic
  alphabet _ := rfl
  load := Sum.elim id fun _ => TilingSideTM.clear
  save := .inl
  label := .arithmetic
  stop := .afterArithmetic

def legalPhase : StackPhaseLink.Phase TilingLegalTM.Alphabet TilingLegalTM.Label TilingLegalTM.Register
    Alphabet Label Register where
  slot := .legal
  alphabet _ := rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label := .legal
  stop := .done

def jump (l : Label) : Code := .load (fun _ => .inr none) (.goto fun _ => l)

def Pass.src : Pass → Stack
  | .input => .input
  | .inputReverse | .previousReverse => .scratch
  | .side => .arithmetic .side
  | .previous => .arithmetic .predecessor

def Pass.dst : Pass → Stack
  | .input | .previous => .scratch
  | .inputReverse => .arithmetic .raw
  | .side => .legal (.inl (.word .side))
  | .previousReverse => .legal (.inl (.word .previous))

def Pass.next : Pass → Label
  | .input => .move .inputReverse
  | .inputReverse => .enterArithmetic
  | .side => .move .previous
  | .previous => .move .previousReverse
  | .previousReverse => .widthFirst

def savedBit : Register → Option Bool := Sum.elim (fun _ => none) id

def readBit (k : Stack) (h : Alphabet k = Bool) (next : Code) : Code :=
  .pop k (fun _ b => .inr (b.map (cast h))) next

def widthCopy (bit : Bool) : Code :=
  readBit (.arithmetic .width) rfl
    (.branch (fun r => (savedBit r).isSome)
      (.push (.legal (.inl .width)) (fun _ => ())
        (.push (.legal (.inl (.word .one))) (fun _ => bit) (jump .widthRest)))
      (jump (.legal .start)))

def moveCode (p : Pass) (src dst : Stack) (hs : Alphabet src = Bool) (hd : Alphabet dst = Bool) : Code :=
  readBit src hs (.branch (fun r => (savedBit r).isSome)
    (.push dst (fun r => cast hd.symm ((savedBit r).getD false)) (jump (.move p))) (jump p.next))

def instructions : Label → Code
  | .start => readBit .input rfl
      (.push (.legal (.inl .corner)) (fun r => (savedBit r).getD false) (jump (.move .input)))
  | .move .input => moveCode .input .input .scratch rfl rfl
  | .move .inputReverse => moveCode .inputReverse .scratch (.arithmetic .raw) rfl rfl
  | .move .side => moveCode .side (.arithmetic .side) (.legal (.inl (.word .side))) rfl rfl
  | .move .previous => moveCode .previous (.arithmetic .predecessor) .scratch rfl rfl
  | .move .previousReverse => moveCode .previousReverse .scratch (.legal (.inl (.word .previous))) rfl rfl
  | .enterArithmetic => .load (fun _ => .inl TilingSideTM.clear) (.goto fun _ => .arithmetic .stripSide)
  | .arithmetic l => StackPhaseLink.code arithmeticPhase (TilingSideTM.instructions l)
  | .afterArithmetic => jump (.move .side)
  | .widthFirst => widthCopy true
  | .widthRest => widthCopy false
  | .legal l => StackPhaseLink.code legalPhase (TilingLegalTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .legal (.inl .output)
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Register
  initialState := .inr none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def ready (l : Label) (s : Tapes) : Cfg := ⟨some l, .inr none, s⟩

def start (raw : List Bool) (isCorner : Bool) : Cfg := initList machine (isCorner :: raw)

def timeBound (length : Nat) : Nat := 2100 * (length + 1) ^ 3

end NPOracle.GridTiling.TilingLegalCompilerTM
