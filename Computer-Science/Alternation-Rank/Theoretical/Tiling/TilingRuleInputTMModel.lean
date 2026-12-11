import Theoretical.Tiling.TilingInputTMModel
import Theoretical.Tiling.TilingSideTMModel
import Theoretical.Machines.Core.StackCopyTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.GridTiling.TilingRuleInputTM

open Turing

inductive Stack where
  | parse (k : TilingInputTM.Stack)
  | count | savedCount
  | rule (k : RankHeaderTM.Stack)
  | arithmetic (k : TilingSideTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .parse k => TilingInputTM.Alphabet k
  | .count | .savedCount => Unit
  | .rule k => RankHeaderTM.Alphabet k
  | .arithmetic k => TilingSideTM.Alphabet k

inductive Label where
  | parse (l : TilingInputTM.Label)
  | check | copyCount (l : StackCopyTM.Label) | enterSplit
  | split (l : RankHeaderTM.Label) | enterArithmetic | arithmetic (l : TilingSideTM.Label) | done
  deriving DecidableEq, Fintype

abbrev Register := TilingInputTM.Register ⊕ (Option Unit ⊕ (RankHeaderTM.Register ⊕ TilingSideTM.Register))
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def source : Stack := .parse (.header .source)
def width : Stack := .parse (.header .width)
def rules : Stack := .parse (.header .signs)
def horizontal : Stack := .rule .signs
def vertical : Stack := rules

def parsePhase : StackPhaseLink.Phase TilingInputTM.Alphabet TilingInputTM.Label TilingInputTM.Register
    Alphabet Label Register where
  slot := .parse
  alphabet _ := rfl
  load := Sum.elim id fun _ => TilingInputTM.clear
  save := .inl
  label := .parse
  stop := .check

def copySlot : StackCopyTM.Stack → Stack
  | .source => width
  | .target => .count
  | .scratch => .savedCount

def copyPhase : StackPhaseLink.Phase (StackCopyTM.Alphabet Unit) StackCopyTM.Label (Option Unit) Alphabet Label Register where
  slot := copySlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) (Sum.elim id fun _ => none)
  save := fun r => .inr (.inl r)
  label := .copyCount
  stop := .enterSplit

def splitSlot : RankHeaderTM.Stack → Stack
  | .source => rules
  | .width => width
  | .positiveRows => .count
  | k => .rule k

def splitPhase : StackPhaseLink.Phase RankHeaderTM.Alphabet RankHeaderTM.Label RankHeaderTM.Register Alphabet Label Register where
  slot := splitSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => RankHeaderTM.clear)
    (Sum.elim (fun _ => RankHeaderTM.clear) (Sum.elim id fun _ => RankHeaderTM.clear))
  save := fun r => .inr (.inr (.inl r))
  label := .split
  stop := .enterArithmetic

def arithmeticSlot : TilingSideTM.Stack → Stack
  | .raw => source
  | k => .arithmetic k

def arithmeticPhase : StackPhaseLink.Phase TilingSideTM.Alphabet TilingSideTM.Label TilingSideTM.Register Alphabet Label Register where
  slot := arithmeticSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => TilingSideTM.clear) (Sum.elim (fun _ => TilingSideTM.clear) (Sum.elim (fun _ => TilingSideTM.clear) id))
  save := fun r => .inr (.inr (.inr r))
  label := .arithmetic
  stop := .done

def jump (r : Register) (l : Label) : Code := .load (fun _ => r) (.goto fun _ => l)

def instructions : Label → Code
  | .parse l => StackPhaseLink.code parsePhase (TilingInputTM.instructions l)
  | .check => .branch (fun r => (parsePhase.load r).accepted)
      (jump (copyPhase.save none) (.copyCount .save)) .halt
  | .copyCount l => StackPhaseLink.code copyPhase (StackCopyTM.instructions l)
  | .enterSplit => jump (splitPhase.save RankHeaderTM.clear) (.split (.row false))
  | .split l => StackPhaseLink.code splitPhase (RankHeaderTM.instructions l)
  | .enterArithmetic => jump (arithmeticPhase.save TilingSideTM.clear) (.arithmetic .stripSide)
  | .arithmetic l => StackPhaseLink.code arithmeticPhase (TilingSideTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := source
  k₁ := horizontal
  Γ := Alphabet
  Λ := Label
  main := .parse .tiles
  σ := Register
  initialState := .inl TilingInputTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def timeBound (length : Nat) : Nat := 64*(length+1)^2

def blank : Tapes := fun _ => []

noncomputable def parsedBank (c : TilingInputTM.Cfg) : Tapes := StackPhaseLink.place parsePhase blank c.stk

def countWord (f : TilingInputTM.Fields) : List Unit := List.replicate f.tiles ()

noncomputable def countedBank (f : TilingInputTM.Fields) : Tapes :=
  StackPhaseLink.place copyPhase (parsedBank (TilingInputTM.final f)) (StackCopyTM.final (countWord f) []).stk

def splitHeader (f : TilingInputTM.Fields) : RankHeaderTM.Header :=
  ⟨f.tiles, f.rules.take (f.tiles*f.tiles), f.rules.drop (f.tiles*f.tiles)⟩

noncomputable def splitBank (f : TilingInputTM.Fields) : Tapes :=
  StackPhaseLink.place splitPhase (countedBank f) (RankHeaderTM.headerFinal (splitHeader f)).stk

noncomputable def resultBank (f : TilingInputTM.Fields) : Tapes :=
  StackPhaseLink.place arithmeticPhase (splitBank f) (TilingSideTM.final f.side).stk

end NPOracle.GridTiling.TilingRuleInputTM
