import Theoretical.Machines.Core.ProgramShapeFieldsTMModel
import Theoretical.Rank.RankHeaderTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.ProgramRawShapeTM

open Turing

inductive Control where
  | afterHeader | width | restore | signs | afterFields | clearArity
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.afterHeader,.width,.restore,.signs,.afterFields,.clearArity]
  (by intro k; cases k <;> simp)

abbrev Stack := ProgramShapeFieldsTM.Stack ⊕ RankHeaderTM.Stack
abbrev Alphabet : Stack → Type
  | .inl k => ProgramShapeFieldsTM.Alphabet k
  | .inr k => RankHeaderTM.Alphabet k
abbrev Label := RankHeaderTM.Label ⊕ (ProgramShapeFieldsTM.Label ⊕ Control)
abbrev Register := RankHeaderTM.Register ⊕ (ProgramShapeFieldsTM.Register ⊕ Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def headerSlot : RankHeaderTM.Stack → Stack
  | .source => .inl .source
  | .width => .inl .remaining
  | k => .inr k

def headerPhase : StackPhaseLink.Phase RankHeaderTM.Alphabet RankHeaderTM.Label RankHeaderTM.Register Alphabet Label Register where
  slot := headerSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .inl
  stop := .inr (.inr .afterHeader)

def shapePhase : StackPhaseLink.Phase ProgramShapeFieldsTM.Alphabet ProgramShapeFieldsTM.Label ProgramShapeFieldsTM.Register
    Alphabet Label Register where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => {}) (Sum.elim id (fun _ => {}))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := .inr (.inr .afterFields)

def codeBit : Register → Option Bool := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)
def jump (l : Control) : Code := .load (fun _ => .inr (.inr none)) (.goto fun _ => .inr (.inr l))
def reject : Code := .load (fun _ => .inr (.inr (some false))) .halt

def instructions : Label → Code
  | .inl l => StackPhaseLink.code headerPhase (RankHeaderTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code shapePhase (ProgramShapeFieldsTM.instructions l)
  | .inr (.inr .afterHeader) => .branch (fun r => (headerPhase.load r).accepted) (jump .width) reject
  | .inr (.inr .width) => .pop (.inl .remaining) (fun _ u => .inr (.inr (some u.isSome)))
      (.branch (fun r => (codeBit r).getD false)
        (.push (.inl .backward) (fun _ => true) (.push (.inr .positiveRows) (fun _ => ()) (jump .width)))
        (.push (.inl .backward) (fun _ => false) (jump .restore)))
  | .inr (.inr .restore) => .pop (.inr .positiveRows) (fun _ u => .inr (.inr (some u.isSome)))
      (.branch (fun r => (codeBit r).getD false) (.push (.inl .remaining) (fun _ => ()) (jump .restore)) (jump .signs))
  | .inr (.inr .signs) => .pop (.inr .signs) (fun _ b => .inr (.inr b))
      (.branch (fun r => (codeBit r).isSome) (.push (.inl .backward) (fun r => (codeBit r).getD false) (jump .signs))
        (.load (fun _ => .inr (.inl {})) (.goto fun _ => .inr (.inl .next))))
  | .inr (.inr .afterFields) => .branch (fun r => (shapePhase.load r).okay) (jump .clearArity) reject
  | .inr (.inr .clearArity) => .pop (.inl .arity) (fun _ u => .inr (.inr (some u.isSome)))
      (.branch (fun r => (codeBit r).getD false) (jump .clearArity) (.load (fun _ => .inl {}) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .inl .source
  k₁ := .inl .output
  Γ := Alphabet
  Λ := Label
  main := .inl .queries
  σ := Register
  initialState := .inl {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def tapes (t : ProgramShapeFieldsTM.Tapes) (signs : List Bool) (used : List Unit) : Tapes
  | .inl k => ProgramShapeFieldsTM.bank t k
  | .inr .positiveRows => used
  | .inr .signs => signs
  | .inr _ => []

def ready (l : Control) (t : ProgramShapeFieldsTM.Tapes) (signs : List Bool) (used : List Unit := []) : Cfg :=
  ⟨some (.inr (.inr l)),.inr (.inr none),tapes t signs used⟩

def timeBound (length : Nat) := 64*(length+1)^2

end NPOracle.ProgramRawShapeTM
